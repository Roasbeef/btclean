import BtcLean.Impl.ISA.StackBlock
import BtcLean.Impl.ISA.RV64.BlockWindow
import BtcLean.Impl.ISA.RV64.CoreShaLibrary

/-!
  # The RV64 SignatureHash frame on the BIP143 path

  The routine keeps 832 bytes of locals and saved registers above its
  stack pointer. Its calls use 4 KiB below it. All of the writes before
  the result is stored fall in this one block, at fixed distances from
  the stack pointer.

  Checked claims:
  * Every aligned offset in the block can be read and written.
  * No write inside the block changes linked code.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.WitnessHash

export StackBlock (spots clearSpot spots_mono spots_cover spots_block spotStore)

open BtcLean.Impl.Btcd.RiscV (Word Memory State storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open CoreSha (Service)

set_option maxRecDepth 65536

/-- The linked address of SignatureHash. -/
abbrev here : Word := coreRV64SignatureHashBase

/-- The stack below the routine's frame, written by its calls. The
offset is -4096 from the stack pointer. -/
def below : Word × Nat := (18446744073709547520#64, 4096)

/-- The stack block of one call: the range used by its calls and the
832 bytes of its frame. -/
abbrev zone : Word × Nat := (below.1, 4928)

/-- Every offset range lies in the stack block. -/
abbrev Within (os : List (Word × Nat)) : Prop := StackBlock.Within zone os

/-- A readable caller range outside the stack block. -/
abbrev Foreign (p : Permissions) (sp a : Word) (n : Nat) : Prop :=
  StackBlock.Foreign p.readable zone sp a n

variable {p : Permissions} {sp a v pc : Word} {os : List (Word × Nat)} {m heap : Memory} {n : Nat}

/-- A writable range contains no executable byte. -/
theorem codeAway {a b : Word} {n k : Nat} (write : Span p.writable a n)
    (text : Span p.executable b k) : DisjointRead a n b k := by
  intro i hi
  by_contra! inside
  have bad := write.2 _ inside
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm a, BitVec.sub_add_cancel] at bad
  exact p.protectedCode _ (text.2 i hi) bad

/-- The mapped code, permissions and alignment for one call. -/
structure Env (p : Permissions) (sp : Word) (m : Memory) : Prop where
  /-- SignatureHash is mapped and executable. -/
  text : Mapped here coreRV64SignatureHash m ∧ TextAccess p here coreRV64SignatureHash.size
  /-- So is each service that it calls. -/
  services : ∀ k : Service, Mapped k.base k.code m ∧ TextAccess p k.base k.code.size
  /-- The stack pointer has the alignment of the calling convention. -/
  aligned : sp.toNat % 16 = 0
  /-- The whole block is readable. -/
  read : Span p.readable (sp + below.1) 4928
  /-- The whole block is writable. -/
  write : Span p.writable (sp + below.1) 4928

private theorem span {permit : Word → Prop} (h : Span permit (sp + below.1) 4928)
    (o : Word) (n : Nat) (fit : (o - below.1).toNat + n ≤ 4928) : Span permit (sp + o) n := by
  have := h.field (o - below.1).toNat n fit
  rwa [StackBlock.rebase zone] at this

/-- A range in the block is readable. -/
theorem Env.load (h : Env p sp m) (o : Word) (n : Nat)
    (fit : (o - below.1).toNat + n ≤ 4928) : Span p.readable (sp + o) n := span h.read o n fit

/-- A range in the block is writable. -/
theorem Env.store (h : Env p sp m) (o : Word) (n : Nat)
    (fit : (o - below.1).toNat + n ≤ 4928) : Span p.writable (sp + o) n := span h.write o n fit

/-- The offsets of naturally aligned accesses inside the block. -/
def Slot (o : Word) (n : Nat) : Prop :=
  (o - below.1).toNat + n ≤ 4928 ∧ o.toNat % n = 0 ∧ 16 % n = 0

instance instDecidableSlot (o : Word) (n : Nat) : Decidable (Slot o n) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Sums of multiples of a divisor of sixteen are multiples of it. -/
theorem aligned_add {a o : Word} {n : Nat} (left : a.toNat % n = 0) (right : o.toNat % n = 0)
    (div : 2 ^ 64 % n = 0) : (a + o).toNat % n = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero div), Nat.add_mod, left, right]
  simp

private theorem Env.even (h : Env p sp m) {o : Word} (slot : Slot o n) :
    (sp + o).toNat % n = 0 := by
  have div : n ∣ 16 := Nat.dvd_of_mod_eq_zero slot.2.2
  exact aligned_add (Nat.mod_eq_zero_of_dvd (div.trans (Nat.dvd_of_mod_eq_zero h.aligned)))
    slot.2.1 (Nat.mod_eq_zero_of_dvd (div.trans (by decide)))

/-- An aligned word of the block can be loaded. -/
theorem Env.get (h : Env p sp m) {o : Word} (slot : Slot o n) :
    DataAccess p.readable (sp + o) n := ⟨h.even slot, h.load o n slot.1⟩

/-- The first word of the frame can be loaded. -/
theorem Env.first (h : Env p sp m) : DataAccess p.readable sp 8 := by
  have := h.get (n := 8) (o := 0) (by decide)
  rwa [show sp + 0 = sp from BitVec.add_zero sp] at this

/-- The code after an aligned store in the block. -/
theorem Env.kept (h : Env p sp m) (code : Mapped here coreRV64SignatureHash heap) {o : Word}
    (slot : Slot o n) (v : Word) : Mapped here coreRV64SignatureHash (storeLE n heap (sp + o) v) :=
  code.afterStore n v (codeAway (h.store o n slot.1) h.text.2.2)

/-- A block that ends in an aligned store to the frame continues with
the code still mapped. -/
theorem Env.put (h : Env p sp m) (code : Mapped here coreRV64SignatureHash heap) {o : Word}
    {r : Nat → Word} {post : State → Prop} (slot : Slot o n)
    (run : Mapped here coreRV64SignatureHash (storeLE n heap (sp + o) v) →
      CheckedArrives p ⟨pc, r, storeLE n heap (sp + o) v⟩ post) :
    DataAccess p.writable (sp + o) n ∧
      CheckedArrives p ⟨pc, r, storeLE n heap (sp + o) v⟩ post :=
  ⟨⟨h.even slot, h.store o n slot.1⟩, run (h.kept code slot v)⟩

/-- The same for a store at the stack pointer. -/
theorem Env.putFirst (h : Env p sp m) (code : Mapped here coreRV64SignatureHash heap)
    {r : Nat → Word} {post : State → Prop}
    (run : Mapped here coreRV64SignatureHash (storeLE 8 heap sp v) →
      CheckedArrives p ⟨pc, r, storeLE 8 heap sp v⟩ post) :
    DataAccess p.writable sp 8 ∧ CheckedArrives p ⟨pc, r, storeLE 8 heap sp v⟩ post := by
  have := h.put (n := 8) (o := 0) (v := v) (pc := pc) (r := r) (post := post) code (by decide)
  rw [show sp + 0 = sp from BitVec.add_zero sp] at this
  exact this run

/-- All linked code survives writes confined to writable ranges. -/
theorem Env.after {rs : List (Word × Nat)} (h : Env p sp m) (keep : Changes rs m heap)
    (own : ∀ r ∈ rs, Span p.writable r.1 r.2) : Env p sp heap := by
  have apart {b : Word} {k : Nat} (ex : Span p.executable b k) : Clear rs b k :=
    fun r mem => codeAway (own r mem) ex
  exact ⟨⟨keep.mapped (apart h.text.2.2) h.text.1, h.text.2⟩,
    fun k => ⟨keep.mapped (apart (h.services k).2.2) (h.services k).1, (h.services k).2⟩,
    h.aligned, h.read, h.write⟩

/-- Writes at offsets inside the block preserve all linked code. -/
theorem Env.within (h : Env p sp m) (keep : Changes (spots sp os) m heap) (fit : Within os) :
    Env p sp heap := by
  refine h.after keep fun r mem => ?_
  obtain ⟨o, inside, rfl⟩ := List.mem_map.mp mem
  exact h.store o.1 o.2 (fit o inside)

/-- A checked path preserves all linked code. -/
theorem Env.trace {s t : State} (h : Env p sp s.mem) (path : CheckedTrace p s t) :
    Env p sp t.mem :=
  ⟨⟨path.mapped h.text.1 h.text.2.2, h.text.2⟩,
    fun k => ⟨path.mapped (h.services k).1 (h.services k).2.2, (h.services k).2⟩,
    h.aligned, h.read, h.write⟩

/-- Follow consecutive stores to the frame. The first name is the
environment, the second the mapping of the current memory and the third
the access to the code. The facts rewrite registers to offsets from the
stack pointer. -/
scoped macro "rv_frame " env:ident code:ident ex:ident " with " "[" facts:ident,* "]" : tactic =>
  `(tactic|
    repeat
      simp (config := { failIfUnchanged := false }) only [$[$facts:term],*]
      refine Env.put $env $code (by decide) ?_
      clear $code
      intro $code:ident
      rv_window $code $ex)

end BtcLean.Impl.ISA.RV64.Eval.WitnessHash
