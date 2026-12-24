import BtcLean.Impl.ISA.RV64.DeletionTest

/-!
  # The opcode step and the result of RV64 findAndDelete

  Without an occurrence at the cursor the routine asks for the next opcode
  boundary. A boundary leads back to the loop head. Without one the routine
  returns the script, or appends the remaining bytes to the output.

  Checked claims:
  * The opcode reader receives the script slice and the cursor.
  * The loop head receives the new boundary, the old cursor as the cut and
    the saved output header.
  * The last move receives the remaining bytes. Both returns load the result
    slice, restore the stack pointer and go to the saved link.
-/

namespace BtcLean.Impl.ISA.RV64.Deletion

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.Execute (frameStore)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp src dst flag back : Word}
  {size cap pos next len : Nat}

/-- The opcode reader is entered with the script slice and the cursor. -/
theorem nextCall (mapped : Mapped btcdRV64FindAndDeleteBase btcdRV64FindAndDelete m)
    (ex : TextAccess p btcdRV64FindAndDeleteBase btcdRV64FindAndDelete.size)
    (read : Span p.readable sp 168) (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp)
    (sizeAt : r 6 = word size) (posAt : r 7 = word pos)
    (srcSlot : readLE m (sp + 128) 8 = src) :
    CheckedArrives p ⟨btcdRV64FindAndDeleteBase + 312, r, m⟩ (fun t =>
      t.pc = btcdRV64ScriptOpEndBase ∧ t.regs 1 = btcdRV64FindAndDeleteBase + 324 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = src ∧ t.regs 11 = word size ∧
      t.regs 13 = word pos ∧ t.mem = m) := by
  rv_block mapped
  rw [stack, srcSlot]
  exact ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    _, .refl, rfl, rfl, stack, rfl, rfl, sizeAt, posAt, rfl⟩

/-- A found boundary leads to the loop head with the saved words. -/
theorem nextFound (mapped : Mapped btcdRV64FindAndDeleteBase btcdRV64FindAndDelete m)
    (ex : TextAccess p btcdRV64FindAndDeleteBase btcdRV64FindAndDelete.size)
    (read : Span p.readable sp 168) (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp)
    (found : r 10 = word next) (small : next < 2 ^ 31)
    (posSlot : readLE m (sp + 72) 8 = word pos) (roomSlot : readLE m (sp + 64) 8 = word size)
    (lenSlot : readLE m (sp + 56) 8 = word len) (dstSlot : readLE m (sp + 104) 8 = dst)
    (flagSlot : readLE m (sp + 55) 1 = flag) :
    CheckedArrives p ⟨btcdRV64FindAndDeleteBase + 324, r, m⟩ (fun t =>
      t.pc = btcdRV64FindAndDeleteBase + 122 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 5 = word next ∧ t.regs 6 = word pos ∧ t.regs 7 = word size ∧
      t.regs 8 = word len ∧ t.regs 9 = flag ∧ t.regs 10 = dst ∧ t.mem = m) := by
  rv_block mapped
  rw [found, word_signed (by omega), ite_eq_left (by simp)]
  rv_block mapped 122
  rw [stack, posSlot, roomSlot, lenSlot, dstSlot, flagSlot]
  exact ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    _, .refl, rfl, stack, rfl, found, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Without a boundary the removal flag selects the script or the suffix
copy. -/
theorem nextNone {changed : Bool}
    (mapped : Mapped btcdRV64FindAndDeleteBase btcdRV64FindAndDelete m)
    (ex : TextAccess p btcdRV64FindAndDeleteBase btcdRV64FindAndDelete.size)
    (read : Span p.readable sp 168) (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp)
    (none : r 10 = -1) (flagSlot : readLE m (sp + 55) 1 = if changed then 1 else 0) :
    CheckedArrives p ⟨btcdRV64FindAndDeleteBase + 324, r, m⟩ (fun t =>
      t.pc = btcdRV64FindAndDeleteBase + (if changed then 336 else 444) ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.mem = m) := by
  rv_block mapped
  rw [none, ite_eq_right (by decide)]
  rv_block mapped
  rw [stack, flagSlot]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  cases changed <;> exact ⟨_, .refl, rfl, stack, rfl, rfl⟩

/-- The three words of the result slice, in store order. -/
def resultSaved (m : Memory) (sp dst : Word) (size len : Nat) : Memory :=
  let m := storeLE 8 m (sp + 112) dst
  let m := storeLE 8 m (sp + 96) (word size)
  storeLE 8 m (sp + 88) (word len)

/-- The suffix copy receives the first free output byte and the remaining
script bytes. -/
theorem suffixCall (mapped : Mapped btcdRV64FindAndDeleteBase btcdRV64FindAndDelete m)
    (ex : TextAccess p btcdRV64FindAndDeleteBase btcdRV64FindAndDelete.size)
    (safe : DisjointRead sp 120 btcdRV64FindAndDeleteBase btcdRV64FindAndDelete.size)
    (write : Span p.writable sp 120) (read : Span p.readable sp 168)
    (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp)
    (srcSlot : readLE m (sp + 128) 8 = src) (sizeSlot : readLE m (sp + 136) 8 = word size)
    (capSlot : readLE m (sp + 144) 8 = word cap)
    (posSlot : readLE m (sp + 72) 8 = word pos)
    (restSlot : readLE m (sp + 96) 8 = word (size - pos))
    (lenSlot : readLE m (sp + 56) 8 = word len) (roomSlot : readLE m (sp + 64) 8 = word size)
    (dstSlot : readLE m (sp + 104) 8 = dst) (inside : pos ≤ size) (fits : size ≤ cap)
    (fit : cap < 2 ^ 63) (short : len ≤ pos) :
    CheckedArrives p ⟨btcdRV64FindAndDeleteBase + 336, r, m⟩ (fun t =>
      t.pc = btcdRV64MemmoveTrampolineBase ∧ t.regs 1 = btcdRV64FindAndDeleteBase + 428 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = dst + word len ∧
      t.regs 11 = src + word (if pos < cap then pos else 0) ∧
      t.regs 12 = word (size - pos) ∧
      t.mem = resultSaved m sp dst size (len + (size - pos))) := by
  have total : word (size - pos) + word len = word (len + (size - pos)) := by
    rw [BitVec.add_comm, word, word, ← BitVec.ofNat_add]
  rv_block mapped
  rw [stack, sizeSlot, posSlot]
  iterate 2 refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by rw [word_value (by omega), word_value (by omega)]; simp; omega)]
  rv_block mapped
  rw [stack, capSlot, srcSlot, restSlot, lenSlot, roomSlot, total, sliceOffset (by omega) fit]
  iterate 5 refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by rw [word_value (by omega), word_value (by omega)]; simp; omega)]
  rv_block mapped 414
  rw [stack, dstSlot]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  iterate 3
    rv_block mapped
    simp only [stack, store64]
    apply frameStore mapped safe write aligned (by decide) (by decide)
    intro mapped
  rv_block mapped
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, rfl, rfl⟩

/-- Both returns load the result slice and go to the saved link. -/
theorem resultReturn {changed : Bool} {ptr : Word}
    (mapped : Mapped btcdRV64FindAndDeleteBase btcdRV64FindAndDelete m)
    (ex : TextAccess p btcdRV64FindAndDeleteBase btcdRV64FindAndDelete.size)
    (read : Span p.readable sp 168) (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp)
    (link : readLE m sp 8 = back) (even : back &&& ~~~1 = back)
    (head : readLE m (sp + if changed then 112 else 128) 8 = ptr)
    (lenSlot : readLE m (sp + if changed then 88 else 136) 8 = word len)
    (capSlot : readLE m (sp + if changed then 96 else 144) 8 = word cap) :
    RunToRet (some p)
      ⟨btcdRV64FindAndDeleteBase + (if changed then 428 else 444), r, m⟩ (fun t =>
      t.pc = back ∧ t.mem = m ∧ t.regs 2 = sp + 120 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = ptr ∧ t.regs 11 = word len ∧ t.regs 12 = word cap) := by
  have access : Need (some p) (fun p => TextAccess p btcdRV64FindAndDeleteBase
      btcdRV64FindAndDelete.size) := Need.some.mpr ex
  cases changed <;> simp only [Bool.false_eq_true, ↓reduceIte] at head lenSlot capSlot ⊢
  all_goals
    rv_block mapped
    rw [stack, link, head, lenSlot, capSlot]
    iterate 3 refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
    refine ⟨?_, even, ?_⟩
    · simpa using Spend.rvSlot (off := 0) (n := 8) read aligned (by decide) (by decide)
        (by decide)
    · simp

end BtcLean.Impl.ISA.RV64.Deletion
