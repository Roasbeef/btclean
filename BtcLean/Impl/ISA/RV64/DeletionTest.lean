import BtcLean.Impl.ISA.RV64.DeletionCopy

/-!
  # The occurrence test of RV64 findAndDelete

  At an opcode boundary the routine compares the pattern with the script. It
  skips the comparison if fewer bytes remain than the pattern has.

  Checked claims:
  * The comparison receives the script bytes at the cursor, the pattern and
    the pattern length.
  * A set result advances the cursor by the pattern length and sets the
    removal flag. A clear result leaves the cursor for the opcode reader.
-/

namespace BtcLean.Impl.ISA.RV64.Deletion

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.Execute (frameStore)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp src ptr flag : Word}
  {size cap pos width : Nat}

/-- The three words saved before a test, in store order. -/
def testSaved (m : Memory) (sp flag : Word) (size pos : Nat) : Memory :=
  let m := storeLE 8 m (sp + 72) (word pos)
  let m := storeLE 1 m (sp + 55) flag
  storeLE 8 m (sp + 96) (word (size - pos))

/-- The routine goes to the comparison if the pattern fits in the remaining
bytes and to the opcode reader otherwise. -/
theorem testLength (mapped : Mapped btcdRV64FindAndDeleteBase btcdRV64FindAndDelete m)
    (ex : TextAccess p btcdRV64FindAndDeleteBase btcdRV64FindAndDelete.size)
    (safe : DisjointRead sp 120 btcdRV64FindAndDeleteBase btcdRV64FindAndDelete.size)
    (write : Span p.writable sp 120) (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp)
    (widthAt : r 5 = word width) (sizeAt : r 6 = word size) (posAt : r 7 = word pos)
    (flagAt : r 8 = flag) (inside : pos ≤ size) (small : size < 2 ^ 31)
    (narrow : width < 2 ^ 31) :
    CheckedArrives p ⟨btcdRV64FindAndDeleteBase + 230, r, m⟩ (fun t =>
      t.pc = btcdRV64FindAndDeleteBase + (if pos + width ≤ size then 252 else 312) ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 5 = word width ∧
      t.regs 6 = word size ∧ t.regs 7 = word pos ∧ t.mem = testSaved m sp flag size pos) := by
  rv_block mapped
  simp only [stack, store64, posAt]
  apply frameStore mapped safe write aligned (by decide) (by decide)
  intro first
  rv_block first
  simp only [stack, flagAt]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have second := first.afterStore 1 flag (safe.storeField 55 1 (by decide))
  rv_block second
  simp only [stack, store64, sizeAt, posAt, word_sub inside]
  apply frameStore second safe write aligned (by decide) (by decide)
  intro third
  rv_block third
  rw [widthAt, word_signed (by omega), word_signed (by omega)]
  by_cases fit : pos + width ≤ size
  · rw [ite_eq_left (by simp; omega)]
    exact ⟨_, .refl, by rw [ite_eq_left fit]; rfl, stack, rfl, widthAt, sizeAt, posAt, rfl⟩
  rw [ite_eq_right (by simp; omega)]
  rv_block third
  rv_block third
  exact ⟨_, .refl, by rw [ite_eq_right fit]; rfl, stack, rfl, widthAt, sizeAt, posAt, rfl⟩

/-- The comparison is entered with both pointers and the pattern length. -/
theorem testCall (mapped : Mapped btcdRV64FindAndDeleteBase btcdRV64FindAndDelete m)
    (ex : TextAccess p btcdRV64FindAndDeleteBase btcdRV64FindAndDelete.size)
    (jump : Mapped btcdRV64MemEqualTrampolineBase btcdRV64MemEqualTrampoline m)
    (jumpEx : TextAccess p btcdRV64MemEqualTrampolineBase btcdRV64MemEqualTrampoline.size)
    (read : Span p.readable sp 168) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp) (widthAt : r 5 = word width) (posAt : r 7 = word pos)
    (srcSlot : readLE m (sp + 128) 8 = src) (capSlot : readLE m (sp + 144) 8 = word cap)
    (ptrSlot : readLE m (sp + 152) 8 = ptr) (positive : 0 < width)
    (fits : pos + width ≤ cap) (fit : cap < 2 ^ 63) :
    CheckedArrives p ⟨btcdRV64FindAndDeleteBase + 252, r, m⟩ (fun t =>
      t.pc = btcdRV64MemEqualBase ∧ t.regs 1 = btcdRV64FindAndDeleteBase + 292 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = src + word pos ∧
      t.regs 11 = ptr ∧ t.regs 12 = word width ∧ t.mem = m) := by
  have total : word width + word pos = word (width + pos) := by
    rw [word, word, word, ← BitVec.ofNat_add]
  rv_block mapped
  rw [stack, capSlot, posAt, widthAt, total]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by rw [word_value fit, word_value (by omega)]; simp; omega)]
  rv_block mapped
  rw [posAt, ite_eq_right (by rw [word_value (by omega), word_value (by omega)]; simp)]
  rv_block mapped
  rw [stack, srcSlot, ptrSlot, posAt, slice_mask (by omega) fit]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  change CheckedArrives p ⟨btcdRV64MemEqualTrampolineBase, _, _⟩ _
  rv_block jump
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, widthAt, rfl⟩

/-- The comparison result selects the opcode reader or another test after
the occurrence. -/
theorem testResult (mapped : Mapped btcdRV64FindAndDeleteBase btcdRV64FindAndDelete m)
    (ex : TextAccess p btcdRV64FindAndDeleteBase btcdRV64FindAndDelete.size)
    (read : Span p.readable sp 168) (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp)
    (widthSlot : readLE m (sp + 160) 8 = word width)
    (sizeSlot : readLE m (sp + 136) 8 = word size)
    (posSlot : readLE m (sp + 72) 8 = word pos) (answer : r 10 = 0 ∨ r 10 = 1) :
    CheckedArrives p ⟨btcdRV64FindAndDeleteBase + 292, r, m⟩ (fun t =>
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.mem = m ∧ t.regs 6 = word size ∧
      ((r 10 = 0 ∧ t.pc = btcdRV64FindAndDeleteBase + 312 ∧ t.regs 7 = word pos) ∨
       (r 10 = 1 ∧ t.pc = btcdRV64FindAndDeleteBase + 230 ∧
        t.regs 5 = word width ∧ t.regs 7 = word (pos + width) ∧ t.regs 8 = 1))) := by
  rv_block mapped
  rw [stack, widthSlot, sizeSlot, posSlot]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rcases answer with no | yes
  · rw [no, ite_eq_right (by decide)]
    exact ⟨_, .refl, stack, rfl, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
  rw [yes, ite_eq_left (by decide)]
  rv_block mapped 230
  refine ⟨_, .refl, ?_⟩
  simp [put_apply, stack, word, BitVec.ofNat_add]

end BtcLean.Impl.ISA.RV64.Deletion
