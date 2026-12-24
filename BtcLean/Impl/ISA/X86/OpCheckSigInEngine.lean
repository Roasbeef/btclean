import BtcLean.Impl.ISA.X86.ExecuteCheckFields
import BtcLean.Impl.ISA.X86.GoEnter
import BtcLean.Impl.ISA.X86.OpCheckSigAround
import BtcLean.Impl.ISA.X86.OpCheckSigSeparate

/-!
  # The engine during the x86-64 CHECKSIG opcode

  Checked claims:
  * The first steps of the opcode change the length of the main stack and the
    space for its arguments. All other facts about the engine stay true.
-/

namespace BtcLean.Impl.ISA.X86.OpCheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute (CheckFields)
open BtcLean.Impl.ISA.X86.NewEngine (child)

/-- The memory of the engine at a call of the opcode. The constructor started
in the memory `m` with the registers `r`. -/
structure InEngine (p : Permissions) (H : GoHeap) (depth : Nat) (live : Word → Prop)
    (old vm pair main : Word) (r : Nat → Word) (m heap : Memory) : Prop where
  /-- The memory around the call. -/
  around : Shared H depth live old vm pair main heap
  /-- The bytes that the engine never changes. -/
  same : ∀ x, Lasting live old x → heap x = m x
  /-- The objects of the constructor. -/
  objects : Separate live old vm pair main
  /-- The arguments of the constructor. -/
  opened : CheckFields vm pair r m heap
  /-- The type assertion of the hash call has its cached answer. -/
  cached : writerAssert.Cached p H heap

variable {p : Permissions} {H : GoHeap} {live : Word → Prop} {old vm pair main b : Word}
  {m heap out : Memory} {r : Nat → Word} {n depth cost : Nat}

/-- What the opcode writes before the signature check. -/
abbrev early (old vm : Word) : List (Word × Nat) := [(vm + 296, 8), (child old - 72 + 8, 40)]

/-- A range that the opcode leaves alone and that is not the length of the
main stack keeps its value. -/
theorem read_early (held : StackArea.Held p H (area old depth))
    (e : GoEffect p writerAssert H (child old - 72) (early old vm) cost heap out)
    (span : Span ((area old depth).Spared H heap) b n) (gap : DisjointRead (vm + 296) 8 b n) :
    readLE out b n = readLE heap b n := by
  refine e.read (span.mono fun _ s => s.safe) fun q one => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at one
  rcases one with rfl | rfl
  · exact gap
  exact fun i hi => held.off_high (off := 8) (span.2 i hi).away (show 8 + 40 ≤ 48 by decide)

/-- The facts survive the first steps of the opcode. -/
theorem InEngine.after (h : InEngine p H depth live old vm pair main r m heap)
    (held : StackArea.Held p H (area old depth))
    (e : GoEffect p writerAssert H (child old - 72) (early old vm) cost heap out) :
    InEngine p H depth live old vm pair main r m out := by
  have engine (off k : Nat) (fits : off + k ≤ 296 ∨ 304 ≤ off ∧ off + k ≤ 440) :
      readLE out (vm + word off) k = readLE heap (vm + word off) k := by
    refine read_early held e (h.around.engine.field off k (by omega)) ?_
    refine DisjointRead.atOffsets vm fun j => ?_
    have := j.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_add, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    change 8 ≤ (2 ^ 64 - 296 + _) % _
    omega
  have row (off : Nat) (fits : off + 8 ≤ 48) :
      readLE out (pair + word off) 8 = readLE heap (pair + word off) 8 :=
    read_early held e (h.around.pair.field off 8 fits)
      ((h.objects.pair.storeField 296 8 (by decide)).field off 8 fits)
  have first := engine 0 4 (by decide)
  rw [show vm + word 0 = vm from BitVec.add_zero vm] at first
  have o := h.opened
  exact {
    around := h.around.after e.grown
    same := fun x last => by
      refine (e.kept x (h.around.one last).safe fun q one => ?_).trans (h.same x last)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at one
      rcases one with rfl | rfl
      · simpa using (h.objects.engine x 1 (single last.1)).storeField 296 8 (by decide) 0
          (by decide)
      exact held.off_high (off := 8) (h.around.one last).away
        (show 8 + 40 ≤ 48 by decide)
    objects := h.objects
    opened := {
      flags := first.trans o.flags
      tx := fun k => by
        refine Eq.trans ?_ (o.tx k)
        have := engine (8 + 8 * k.val) 8 (by have := k.isLt; omega)
        rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc] at this
      index := (engine 72 8 (by decide)).trans o.index
      cache := (engine 88 8 (by decide)).trans o.cache
      scripts := ⟨(engine 128 8 (by decide)).trans o.scripts.1,
        (engine 136 8 (by decide)).trans o.scripts.2⟩
      place := ⟨(engine 152 8 (by decide)).trans o.place.1,
        (engine 168 8 (by decide)).trans o.place.2⟩
      legacy := ⟨(engine 392 8 (by decide)).trans o.legacy.1,
        (engine 424 8 (by decide)).trans o.legacy.2⟩
      locking := by
        have l := o.locking
        simp only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat] at l ⊢
        exact ⟨(row 24 (by decide)).trans l.1, (row 32 (by decide)).trans l.2.1,
          (row 40 (by decide)).trans l.2.2⟩ }
    cached := e.cached h.cached }

end BtcLean.Impl.ISA.X86.OpCheckSig
