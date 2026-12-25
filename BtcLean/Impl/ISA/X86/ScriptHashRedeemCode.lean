import BtcLean.Impl.ISA.SameStore
import BtcLean.Impl.ISA.X86.ScriptHashExitCode

/-!
  # The redeem script object of VerifyScript on x86-64

  The top element of the copied stack becomes a script object. Up to 28
  bytes are stored in the object itself, and a longer script gets a block.

  Checked claims:
  * The bytes are copied one by one to the place that the size selects.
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

variable {p : Permissions} {m : Memory} {fs sp top_ a new keep : Word} {l i left : Nat}
  {r : Nat → Word} {f : Flags} {bytes : List UInt8}

/-- The registers while the script is copied. -/
def FillSite (top_ a : Word) (l : Nat) (r : Nat → Word) (t : State) : Prop :=
  Kept r t ∧ t.regs 12 = r 12 ∧ t.regs 14 = r 14 ∧ t.regs 6 = top_ ∧ t.regs 3 = a ∧
  t.regs 13 = a + word l

/-- The top element is loaded and the object is cleared. -/
theorem redeemLoad (linked : Linked p m) (room : StackRoom p 68560 768 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 752#64) (r6 : r 6 = top_) (small : l ≤ 520)
    (read : UserSpan p.readable (top_ + 18446744073709551592#64) 24)
    (first : readLE m (top_ + 18446744073709551592#64) 8 = a)
    (last : readLE m (top_ + 18446744073709551600#64) 8 = a + word l) :
    CheckedArrives p ⟨verifyEntry + 2304, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes (spots sp [(16#64, 16), (240#64, 32)]) m heap ∧
      if l ≤ 28 then t.pc = verifyEntry + 2885 ∧ t.fsBase = fs ∧ FillSite top_ a l r t ∧
        t.regs 0 = word l ∧ t.mem = heap
      else Calling sp fs (put (put r 13 (a + word l)) 3 a) heap (HeapService.malloc).base
        (verifyEntry + 2378) t ∧ t.regs 7 = word l ∧ readLE heap (sp + 16#64) 8 = top_ ∧
        readLE heap (sp + 24#64) 8 = word l) := by
  have ex := (linkedPiece linked .redeem).2
  replace linked := (linkedPiece linked .redeem).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 2304 = Piece.redeem.base + 200 by decide]
  x86_block linked
  x86_norm [top, frame, r6, first, last, Counts.distance]
  have low : UserSpan p.readable (top_ + 18446744073709551592#64) 8 := by
    simpa using read.field 0 8 (by decide)
  have high : UserSpan p.readable (top_ + 18446744073709551600#64) 8 := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using read.field 8 8 (by decide)
  refine ⟨high, low, (store_next linked ex (room.store _ _ (by decide)) fun linked => ?_)⟩
  clear high low
  x86_steps 2 linked ex room [top, frame, r6, first, last, Counts.distance]
  have small32 : ((word l).truncate 32).zeroExtend 64 = word l := Counts.low (by omega)
  have value : (word l).toNat = l := Counts.value (by omega)
  x86_steps 1 linked ex room [top, frame, r6, small32, Counts.low28, value, Counts.distance,
    Counts.inline (show l < 2 ^ 64 by omega)]
  by_cases short : l ≤ 28
  · simp only [short, decide_true, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, _, ?_, by dsimp only; decide, rfl,
      ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, r6, rfl, rfl⟩, rfl, rfl⟩
    spot_changes
  · simp only [short, decide_false, Bool.false_eq_true, ↓reduceIte]
    x86_steps 3 linked ex room [top, frame, r6, small32]
    refine ⟨by dsimp only; decide, _, .refl, _, ?_,
      ⟨by dsimp only [HeapService.base]; decide, rfl, by rw [linkSlot_eq]; rfl,
        by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl, by stack_reads,
      by stack_reads⟩
    spot_changes

/-- A short script goes into the object itself. -/
theorem redeemInline (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) :
    CheckedArrives p ⟨verifyEntry + 2885, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 2443 ∧ t.fsBase = fs ∧ t.regs 2 = sp + 240#64 ∧
      (∀ j, j ≠ 1 → j ≠ 2 → t.regs j = r j) ∧
      t.mem = storeLE 8 m (sp + 24#64) (sp + 240#64)) := by
  have ex := (linkedPiece linked .verdict).2
  replace linked := (linkedPiece linked .verdict).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 2885 = Piece.verdict.base + 213 by decide]
  x86_steps 2 linked ex room [frame]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl,
    fun j one two => by simp [put_apply, one, two], rfl⟩

/-- The block for a longer script is there. -/
theorem redeemGranted (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) (some : r 0 ≠ 0) (cell : readLE m (sp + 16#64) 8 = top_)
    (size : readLE m (sp + 24#64) 8 = word l) (small : l ≤ 520) :
    CheckedArrives p ⟨verifyEntry + 2378, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 2443 ∧ t.fsBase = fs ∧ Kept r t ∧ t.regs 12 = r 12 ∧
      t.regs 14 = r 14 ∧ t.regs 6 = top_ ∧ t.regs 3 = r 3 ∧ t.regs 13 = r 13 ∧
      t.regs 2 = r 0 ∧ t.regs 0 = word (l + 29) ∧
      Changes (spots sp [(24#64, 8), (240#64, 16)]) m t.mem ∧
      Cells t.mem sp [(24#64, 8, sp + 240#64), (240#64, 8, r 0)]) := by
  have ex := (linkedPiece linked .redeem).2
  replace linked := (linkedPiece linked .redeem).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 2378 = Piece.redeem.base + 274 by decide]
  have test : (r 0 == 0#64) = false := by simpa using some
  x86_steps 1 linked ex room [frame, cell, size, test, Bool.false_eq_true, ↓reduceIte]
  x86_steps 3 linked ex room [frame, cell, size]
  have low : ((word l).truncate 32).zeroExtend 64 = word l := Counts.low (by omega)
  have big : (!decide ((((word l).truncate 32).zeroExtend 64).toNat <
      ((18446744073709551587#64).truncate 32 |>.zeroExtend 64).toNat)) = false := by
    rw [low, Counts.value (by omega)]
    simp only [Bool.not_eq_false', decide_eq_true_eq]
    exact Nat.lt_of_le_of_lt small (by decide)
  x86_steps 1 linked ex room [big, Bool.false_eq_true, ↓reduceIte] 339
  have grown : ((word l + 29#64).truncate 32).zeroExtend 64 = word (l + 29) := by
    rw [show word l + 29#64 = word (l + 29) from Counts.add l 29, Counts.low (by omega)]
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl,
    rfl, rfl, rfl, rfl, grown, by dsimp only; spot_changes, ?_⟩
  simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true]
  stack_reads
  exact ⟨trivial, trivial⟩

/-- The size is stored and the byte loop starts. -/
theorem fillStart (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) (r3 : r 3 = a) (r13 : r 13 = a + word l) (small : l ≤ 520)
    (cell : readLE m (sp + 56#64) 8 = keep) {v : Word} (r0 : r 0 = v) :
    CheckedArrives p ⟨verifyEntry + 2443, r, f, m, fs⟩ (fun t =>
      t.pc = (if l = 0 then verifyEntry + 2492 else verifyEntry + 2469) ∧ t.fsBase = fs ∧
      Kept r t ∧ t.regs 12 = r 12 ∧ t.regs 14 = r 14 ∧ t.regs 6 = r 6 ∧ t.regs 3 = a ∧
      t.regs 2 = r 2 ∧ t.regs 7 = word l ∧ t.regs 0 = 0 ∧ t.regs 10 = keep ∧
      t.mem = storeLE 4 m (sp + 268#64) v) := by
  have ex := (linkedPiece linked .redeem).2
  replace linked := (linkedPiece linked .redeem).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 2443 = Piece.redeem.base + 339 by decide]
  x86_steps 1 linked ex room [frame, r3, r13, r0]
  x86_steps 1 linked ex room [frame, r3, r13, cell, Counts.distance]
  by_cases none : l = 0
  · have test : (a == a + word l) = true := by simp [none, word]
    simp only [test, ↓reduceIte]
    simp only [none, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl,
      rfl, r3, rfl, rfl, zeroLow, rfl, rfl⟩
  · have test : (a == a + word l) = false := by
      rw [Bool.beq_comm]
      exact Counts.differ a (by omega) (by omega)
    simp only [test, none, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl,
      rfl, r3, rfl, rfl, zeroLow, rfl, rfl⟩

/-- One byte is copied. -/
theorem fillByte (linked : Linked p m) (r3 : r 3 = a) (r2 : r 2 = new) (r0 : r 0 = word i)
    (r7 : r 7 = word l) (small : l ≤ 520) (lt : i < l)
    (read : UserSpan p.readable (a + word i) 1) (write : UserSpan p.writable (new + word i) 1) :
    CheckedArrives p ⟨verifyEntry + 2469, r, f, m, fs⟩ (fun t =>
      t.pc = (if i + 1 = l then verifyEntry + 2485 else verifyEntry + 2469) ∧ t.fsBase = fs ∧
      t.regs 0 = word (i + 1) ∧ (∀ j, j ≠ 0 → j ≠ 1 → t.regs j = r j) ∧
      t.mem = storeLE 1 m (new + word i) (readLE m (a + word i) 1)) := by
  have ex := (linkedPiece linked .redeem).2
  replace linked := (linkedPiece linked .redeem).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 2469 = Piece.redeem.base + 365 by decide]
  x86_steps 1 linked ex linked [r3, r2, r0, r7]
  x86_steps 1 linked ex linked [r3, r2, r0, r7]
  rw [show word i + 1#64 = word (i + 1) from Counts.add i 1]
  have test : (!word l == word (i + 1)) = !decide (i + 1 = l) := by
    rw [Counts.same (by omega) (by omega)]
    simp [eq_comm]
  by_cases last : i + 1 = l
  · simp only [test, decide_eq_true last, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [last, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, last ▸ rfl,
      fun j zero one => by simp [put_apply, zero, one], rfl⟩
  · simp only [test, last, decide_false, Bool.not_false, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl,
      fun j zero one => by simp [put_apply, zero, one], rfl⟩

/-- The loop has finished. -/
theorem fillDone (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) (r10 : r 10 = keep) (cell : readLE m (sp + 56#64) 8 = keep) :
    CheckedArrives p ⟨verifyEntry + 2485, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 2492 ∧ t.fsBase = fs ∧ (∀ j, t.regs j = r j) ∧ t.mem = m) := by
  have ex := (linkedPiece linked .redeem).2
  replace linked := (linkedPiece linked .redeem).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 2485 = Piece.redeem.base + 381 by decide]
  x86_steps 1 linked ex room [frame, r10, store_same cell] 388
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun _ => rfl, rfl⟩

end BtcLean.Impl.ISA.X86.ScriptHash
