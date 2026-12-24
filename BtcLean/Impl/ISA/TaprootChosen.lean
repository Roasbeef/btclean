import BtcLean.Impl.ISA.GoNest
import BtcLean.Impl.ISA.TaprootGiven
import BtcLean.Impl.ISA.TaprootOptions
import BtcLean.Impl.ISA.TaprootSeat

/-!
  # The options of the btcd BIP341 signature hash while they are applied

  The function allocates an options object and passes it to each option of its
  caller. An option can store the hash of an annex, or the fields of the BIP342
  extension. A hash can lie in an object that the option allocated.

  Checked claims:
  * A zero object holds no annex and no extension.
  * The object and the hashes count as inputs of the rest of the function.
-/

namespace BtcLean.Impl.ISA.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (ScriptPathExtension)

/-- The annex and the extension that the options select. -/
abbrev Picked := Option (List UInt8) × Option ScriptPathExtension

/-- An input, or a byte of one of the objects. -/
def Among (I : Word → Prop) (os : List (Word × Nat)) (x : Word) : Prop :=
  I x ∨ ∃ r ∈ os, Near r.1 r.2 x

/-- The options object at `q` holds the selection. The objects `os` were free
at `first`, and they include the options object. -/
structure Chosen (p : Permissions) (H : GoHeap) (a : StackArea) (I : Word → Prop) (first : Memory)
    (os : List (Word × Nat)) (q : Word) (x : Picked) (m : Memory) : Prop where
  /-- The function owns the objects. -/
  fresh : GoLocals.Fresh p H a I first m os
  /-- The options object. -/
  object : (q, 64) ∈ os
  /-- Its contents. -/
  holds : OptionsAt (fun x => p.readable x ∧ Among I os x) m q x.1 x.2
  /-- The hash of the annex lies outside the object. -/
  annex : x.1 ≠ none → DisjointRead q 64 (readLE m (q + 8) 8) 32
  /-- The leaf hash lies outside the object. -/
  leaf : x.2 ≠ none → DisjointRead q 64 (readLE m (q + 32) 8) 32

variable {C : GoAssert} {p : Permissions} {H : GoHeap} {a : StackArea} {g q : Word}
  {I : Word → Prop} {start first m heap : Memory} {os rs : List (Word × Nat)} {x : Picked}
  {cost n : Nat}

/-- The bytes of an owned object are allowed. -/
theorem Chosen.span {r : Word × Nat} (h : GoLocals.Fresh p H a I first m os) (mem : r ∈ os) :
    Span (fun x => p.readable x ∧ Among I os x) r.1 r.2 := by
  have own := (h r mem).1.read
  exact ⟨own.1, fun i hi => ⟨own.2 i hi, .inr ⟨r, mem, (Near.span own).2 i hi⟩⟩⟩

/-- A new object holds no selection. -/
theorem Chosen.empty (own : GoLocals.Fresh p H a I first m [(q, 64)]) (align : q.toNat % 8 = 0)
    (zero : ∀ i, i < 64 → m (q + word i) = 0) :
    Chosen p H a I first [(q, 64)] q (none, none) m where
  fresh := own
  object := .head _
  annex := fun no => absurd rfl no
  leaf := fun no => absurd rfl no
  holds := {
    object := Chosen.span own (.head _)
    aligned := align
    flag := by simpa [word] using zero 0 (by decide)
    plain := fun _ => by
      have byte (j : Nat) (hj : j < 8) : m (q + 8 + BitVec.ofNat 64 j) = 0 := by
        rw [BitVec.add_assoc, show (8 : Word) + BitVec.ofNat 64 j = word (8 + j) from
          (BitVec.ofNat_add 8 j).symm]
        exact zero _ (by omega)
      simp only [readLE, byte 0 (by decide), byte 1 (by decide), byte 2 (by decide),
        byte 3 (by decide), byte 4 (by decide), byte 5 (by decide), byte 6 (by decide),
        byte 7 (by decide)]
      decide
    annexed := fun _ no => by cases no
    leaf := fun _ no => by cases no }

/-- The selection stays the same if an effect spares the objects. -/
theorem Chosen.kept (h : Chosen p H a I first os q x m) (f : GoFrame p H a g I start m)
    (e : GoEffect p C H a.sp rs cost m heap) (inputs : ∀ x, I x → ∀ r ∈ rs, r.2 ≤ (x - r.1).toNat)
    (spare : ∀ r ∈ os, Clear rs r.1 r.2) : Chosen p H a I first os q x heap := by
  have same : ∀ y, p.readable y ∧ Among I os y → heap y = m y := fun y mem => by
    rcases mem.2 with mem | ⟨r, mem, near⟩
    · exact e.kept y (f.safe y mem) (inputs y mem)
    have safe := (h.fresh r mem).1.safe.2 _ near
    have out := fun c one => spare r mem c one _ near
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      at safe out
    exact e.kept y safe out
  exact {
    fresh := fun r mem => ⟨(h.fresh r mem).1.after e.grown, (h.fresh r mem).2⟩
    object := h.object
    holds := h.holds.kept same
    annex := fun some => by
      rw [show readLE heap (q + 8) 8 = _ from
        read_kept same (h.holds.object.field 8 8 (by decide))]
      exact h.annex some
    leaf := fun some => by
      rw [show readLE heap (q + 32) 8 = _ from
        read_kept same (h.holds.object.field 32 8 (by decide))]
      exact h.leaf some }

/-- The objects become inputs. -/
theorem Chosen.frame (h : Chosen p H a I first os q x m) (f : GoFrame p H a g I start m) :
    GoFrame p H a g (Among I os) m m := by
  refine f.rebase.protect (fun y mem => ?_) fun y mem => ?_
  all_goals
    obtain ⟨r, mem, near⟩ := mem
    have own := (h.fresh r mem).1
  · have off := own.off.2 _ near
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at off
  have safe := own.safe.2 _ near
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at safe

end BtcLean.Impl.ISA.Taproot
