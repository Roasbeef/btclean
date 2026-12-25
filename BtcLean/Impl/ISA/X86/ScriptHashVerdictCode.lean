import BtcLean.Impl.ISA.X86.ScriptHashHeld
import BtcLean.Impl.ISA.X86.ScriptHashTestCode

/-!
  # The steps after the redeem script on x86-64

  Once the redeem script has run, VerifyScript releases its block and
  leaves through one of the common exits.

  Checked claims:
  * free gets the block of a long redeem script. A short one has no block.
  * A false top element sets the reference status.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter (Linked)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp err obj dst flags out stop : Word} {l : Nat}
  {r : Nat → Word} {f : Flags}

/-- The size word of a short script is at most 28. -/
private theorem heldTest (small : l ≤ 520) :
    (decide ((heldSize l).toNat < (28#64).toNat) || heldSize l == 28#64) = decide (l ≤ 28) := by
  unfold heldSize
  split
  · next le => rw [Counts.value (by omega), Counts.inline (by omega)]
  · next gt =>
    rw [Counts.value (by omega), Counts.inline (by omega), decide_eq_false gt]
    exact decide_eq_false (by omega)

/-- The status after a false top element. -/
theorem secondFalse (linked : Linked p m) (r15 : r 15 = err) (some : err ≠ 0)
    (own : UserSpan p.writable err 4) :
    CheckedArrives p ⟨verifyEntry + 2843, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 2855 ∧ t.fsBase = fs ∧ (∀ j, t.regs j = r j) ∧
      t.mem = storeLE 4 m err 2#64) := by
  have ex := (linkedPiece linked .verdict).2
  replace linked := (linkedPiece linked .verdict).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 2843 = Piece.verdict.base + 171 by decide]
  x86_steps 1 linked ex linked [r15, present some, Bool.false_eq_true, ↓reduceIte]
  x86_block linked 183
  x86_norm [r15]
  refine ⟨own, (store_next linked ex own fun linked => ?_).2⟩
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun _ => rfl, rfl⟩

/-- After a failure the size of the redeem script is tested. -/
theorem failedSize (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) (small : l ≤ 520)
    (size : readLE m (sp + 268#64) 4 = heldSize l) :
    CheckedArrives p ⟨verifyEntry + 2855, r, f, m, fs⟩ (fun t =>
      t.pc = (if l ≤ 28 then verifyEntry + 1629 else verifyEntry + 2868) ∧ t.fsBase = fs ∧
      (∀ j, t.regs j = r j) ∧ t.mem = m) := by
  have ex := (linkedPiece linked .verdict).2
  replace linked := (linkedPiece linked .verdict).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 2855 = Piece.verdict.base + 183 by decide]
  x86_steps 1 linked ex room [frame, size, heldSize_low small, Counts.low28, heldTest small]
  exact ⟨by dsimp only; split <;> decide, _, .refl, by
    dsimp only
    simp only [decide_eq_true_eq]
    split <;> decide, rfl, fun _ => rfl, rfl⟩

/-- Its block goes back. -/
theorem failedFree (linked : Linked p m) (room : StackRoom p 68560 768 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 752#64) (block : readLE m (sp + 240#64) 8 = dst) :
    CheckedArrives p ⟨verifyEntry + 2868, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m (HeapService.free).base (verifyEntry + 2880) t ∧ t.regs 7 = dst) := by
  have ex := (linkedPiece linked .verdict).2
  replace linked := (linkedPiece linked .verdict).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 2868 = Piece.verdict.base + 196 by decide]
  x86_steps 1 linked ex room [top, frame, block]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only [HeapService.base]; decide, rfl,
        by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl⟩

/-- The two ways join. -/
theorem failedJoin (linked : Linked p m) :
    CheckedArrives p ⟨verifyEntry + 2880, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 1629 ∧ t.fsBase = fs ∧ (∀ j, t.regs j = r j) ∧ t.mem = m) := by
  have ex := (linkedPiece linked .verdict).2
  replace linked := (linkedPiece linked .verdict).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 2880 = Piece.verdict.base + 208 by decide]
  x86_steps 1 linked ex linked []
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun _ => rfl, rfl⟩

/-- The verdict is false. -/
theorem failedVerdict (linked : Linked p m) :
    CheckedArrives p ⟨verifyEntry + 1629, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 1088 ∧ t.fsBase = fs ∧ t.regs 12 = 0 ∧
      (∀ j, j ≠ 12 → t.regs j = r j) ∧ t.mem = m) := by
  have ex := (linkedPiece linked .test).2
  replace linked := (linkedPiece linked .test).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 1629 = Piece.test.base + 171 by decide]
  x86_steps 1 linked ex linked []
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, zeroLow,
    fun j other => by simp [put_apply, other], rfl⟩

/-- After success the witness flag is tested first. -/
theorem acceptedFlag (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) (flag : readLE m (sp + 32#64) 4 = witnessFlag flags) :
    CheckedArrives p ⟨verifyEntry + 2760, r, f, m, fs⟩ (fun t =>
      t.pc = (if witnessFlag flags = 0 then verifyEntry + 2776 else verifyEntry + 2917) ∧
      t.fsBase = fs ∧ Kept r t ∧ t.regs 12 = r 12 ∧ t.mem = m) := by
  have ex := (linkedPiece linked .verdict).2
  replace linked := (linkedPiece linked .verdict).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 2760 = Piece.verdict.base + 88 by decide]
  have low : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
      (BitVec.truncate 32 (witnessFlag flags)))) = witnessFlag flags := by
    simp only [witnessFlag]
    bv_decide
  x86_steps 1 linked ex room [frame, flag, low]
  by_cases off : witnessFlag flags = 0#64
  · have test : (witnessFlag flags == 0#64) = true := by simpa using off
    simp only [test, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [off, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
  · have test : (witnessFlag flags == 0#64) = false := by simpa using off
    simp only [test, Bool.not_false, ↓reduceIte]
    simp only [off, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩

/-- The size of the redeem script is tested. -/
theorem acceptedSize (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) (small : l ≤ 520)
    (size : readLE m (sp + 268#64) 4 = heldSize l) :
    CheckedArrives p ⟨verifyEntry + 2776, r, f, m, fs⟩ (fun t =>
      t.pc = (if l ≤ 28 then verifyEntry + 2789 else verifyEntry + 3464) ∧
      t.fsBase = fs ∧ Kept r t ∧ t.regs 12 = r 12 ∧ t.mem = m) := by
  have ex := (linkedPiece linked .verdict).2
  replace linked := (linkedPiece linked .verdict).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 2776 = Piece.verdict.base + 104 by decide]
  x86_steps 1 linked ex room [frame, size, heldSize_low small, Counts.low28, heldTest small]
  by_cases le : l ≤ 28
  · simp only [le, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
  · simp only [le, decide_false, Bool.not_false, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩

/-- Its block goes back. -/
theorem acceptedFree (linked : Linked p m) (room : StackRoom p 68560 768 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 752#64) (block : readLE m (sp + 240#64) 8 = dst) :
    CheckedArrives p ⟨verifyEntry + 3464, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m (HeapService.free).base (verifyEntry + 3476) t ∧ t.regs 7 = dst) := by
  have ex := (linkedPiece linked .last).2
  replace linked := (linkedPiece linked .last).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 3464 = Piece.last.base + 0 by decide]
  x86_steps 1 linked ex room [top, frame, block]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only [HeapService.base]; decide, rfl,
        by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl⟩

/-- The two ways join. -/
theorem acceptedJoin (linked : Linked p m) :
    CheckedArrives p ⟨verifyEntry + 3476, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 2789 ∧ t.fsBase = fs ∧ (∀ j, t.regs j = r j) ∧ t.mem = m) := by
  have ex := (linkedPiece linked .last).2
  replace linked := (linkedPiece linked .last).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 3476 = Piece.last.base + 12 by decide]
  x86_steps 1 linked ex linked []
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun _ => rfl, rfl⟩

/-- Without the clean-stack flag the success exit follows. -/
theorem acceptedExit (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) (cell : readLE m (sp + 88#64) 4 = flags)
    (clean : flags &&& 256#64 = 0) :
    CheckedArrives p ⟨verifyEntry + 2789, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 1021 ∧ t.fsBase = fs ∧ Kept r t ∧ t.regs 12 = r 12 ∧ t.mem = m) := by
  have ex := (linkedPiece linked .verdict).2
  replace linked := (linkedPiece linked .verdict).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 2789 = Piece.verdict.base + 117 by decide]
  x86_steps 1 linked ex room [frame, cell]
  have test : (BitVec.zeroExtend 64 (BitVec.truncate 32 (flags &&& 256#64)) == 0#64) = true := by
    rw [clean]
    decide
  simp only [test, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩

/-- With the witness flag the redeem script is tested for a witness program. -/
theorem heldCall (linked : Linked p m) (room : StackRoom p 68560 768 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 752#64) (cell : readLE m (sp + 24#64) 8 = obj) :
    CheckedArrives p ⟨verifyEntry + 2917, r, f, m, fs⟩ (fun t =>
      Calling sp fs r (storeLE 8 m (sp + 16#64) (sp + 176#64)) programEntry (verifyEntry + 2953)
        t ∧ t.regs 7 = obj) := by
  have ex := (linkedPiece linked .verdict).2
  replace linked := (linkedPiece linked .verdict).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 2917 = Piece.verdict.base + 245 by decide]
  x86_steps 2 linked ex room [top, frame, cell]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl,
    by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl⟩

/-- It is not one. -/
theorem heldReturn (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) (value : r 0 = 0) :
    CheckedArrives p ⟨verifyEntry + 2953, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 3584 ∧ t.fsBase = fs ∧ Kept r t ∧ t.regs 12 = r 12 ∧ t.mem = m) := by
  have ex := (linkedPiece linked .verdict).2
  replace linked := (linkedPiece linked .verdict).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 2953 = Piece.verdict.base + 281 by decide]
  x86_steps 1 linked ex room [frame, value, zeroResult, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩

/-- The size of the redeem script is tested. -/
theorem heldSizeTest (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) (small : l ≤ 520)
    (size : readLE m (sp + 268#64) 4 = heldSize l) :
    CheckedArrives p ⟨verifyEntry + 3584, r, f, m, fs⟩ (fun t =>
      t.pc = (if l ≤ 28 then verifyEntry + 3593 else verifyEntry + 3697) ∧
      t.fsBase = fs ∧ Kept r t ∧ t.regs 12 = r 12 ∧ t.mem = m) := by
  have ex := (linkedPiece linked .last).2
  replace linked := (linkedPiece linked .last).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 3584 = Piece.last.base + 120 by decide]
  x86_steps 1 linked ex room [frame, size, heldSize_low small, Counts.low28, heldTest small]
  by_cases le : l ≤ 28
  · simp only [le, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
  · simp only [le, decide_false, Bool.not_false, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩

/-- Its block goes back. -/
theorem heldFree (linked : Linked p m) (room : StackRoom p 68560 768 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 752#64) (block : readLE m (sp + 240#64) 8 = dst) :
    CheckedArrives p ⟨verifyEntry + 3697, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m (HeapService.free).base (verifyEntry + 3709) t ∧ t.regs 7 = dst) := by
  have ex := (linkedPiece linked .last).2
  replace linked := (linkedPiece linked .last).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 3697 = Piece.last.base + 233 by decide]
  x86_steps 1 linked ex room [top, frame, block]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only [HeapService.base]; decide, rfl,
    by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl⟩

/-- The two ways join. -/
theorem heldJoin (linked : Linked p m) :
    CheckedArrives p ⟨verifyEntry + 3709, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 3593 ∧ t.fsBase = fs ∧ (∀ j, t.regs j = r j) ∧ t.mem = m) := by
  have ex := (linkedPiece linked .last).2
  replace linked := (linkedPiece linked .last).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 3709 = Piece.last.base + 245 by decide]
  x86_steps 1 linked ex linked []
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun _ => rfl, rfl⟩

/-- Without the clean-stack flag the test of the witness follows. -/
theorem heldExit (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) (cell : readLE m (sp + 88#64) 4 = flags)
    (clean : flags &&& 256#64 = 0) (first : readLE m (sp + 112#64) 8 = out)
    (last : readLE m (sp + 120#64) 8 = stop) :
    CheckedArrives p ⟨verifyEntry + 3593, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 1543 ∧ t.fsBase = fs ∧ Kept r t ∧ t.regs 12 = r 12 ∧
      t.regs 0 = out ∧ t.regs 2 = stop ∧ t.mem = m) := by
  have ex := (linkedPiece linked .last).2
  replace linked := (linkedPiece linked .last).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 3593 = Piece.last.base + 129 by decide]
  have test : (BitVec.zeroExtend 64 (BitVec.truncate 32 (flags &&& 256#64)) == 0#64) = true := by
    rw [clean]
    decide
  x86_steps 1 linked ex room [frame, cell, test, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  x86_steps 1 linked ex room [frame, first, last]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl,
    rfl, rfl⟩

end BtcLean.Impl.ISA.X86.ScriptHash
