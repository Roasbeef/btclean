import BtcLean.Impl.ISA.X86.ScriptHashCopyCode
import BtcLean.Impl.ISA.X86.ScriptHashExitCode
import BtcLean.Impl.ISA.X86.ScriptHashTestCode

/-!
  # The code of VerifyScript for a bare locking script on x86-64

  A bare script is neither a script hash nor a witness program. Without the
  flag for a script hash VerifyScript keeps no copy of the stack and skips
  both tests.

  Checked claims:
  * After the test for a script hash fails, only the witness is left to
    check, and only if the witness flag is set.
  * Without both flags the function goes from a true top element straight to
    the success exit.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter (Linked)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp flags out stop : Word} {r : Nat → Word} {f : Flags}

/-- The locking script is not a script hash. -/
theorem bareReturn (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) (value : (r 0).truncate 8 = 0#8)
    (word_ : readLE m (sp + 88#64) 4 = flags) (clean : flags &&& 256#64 = 0)
    (active : readLE m (sp + 32#64) 4 = witnessFlag flags)
    (first : readLE m (sp + 112#64) 8 = out) (last : readLE m (sp + 120#64) 8 = stop) :
    CheckedArrives p ⟨verifyEntry + 1491, r, f, m, fs⟩ (fun t =>
      t.pc = (if witnessFlag flags = 0 then verifyEntry + 1035 else verifyEntry + 1543) ∧
      t.fsBase = fs ∧ Kept r t ∧ t.regs 0 = out ∧ t.regs 2 = stop ∧ t.regs 12 = r 12 ∧
      t.mem = m) := by
  have ex := (linkedPiece linked .test).2
  replace linked := (linkedPiece linked .test).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 1491 = Piece.test.base + 33 by decide]
  x86_steps 1 linked ex room [value, zeroResult, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have off : (BitVec.zeroExtend 64 (BitVec.truncate 32 flags) &&& 256#64 == 0#64) = true := by
    clear * - clean
    bv_decide
  x86_steps 1 linked ex room [frame, word_, clean, off, zeroLow, beq_self_eq_true,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  x86_steps 1 linked ex room [frame, active, first, last]
  by_cases none : witnessFlag flags = 0#64
  · simp only [none, zeroLow, beq_self_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl,
      rfl, rfl⟩
  · have test : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
        (BitVec.truncate 32 (witnessFlag flags)))) == 0#64) = false := by
      simp only [witnessFlag] at none ⊢
      clear * - none
      bv_decide
    simp only [none, test, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl,
      rfl, rfl⟩

/-- The first call has succeeded, and the flag for a script hash is off. -/
theorem firstPlain (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (top : r 4 = sp + 18446744073709551600#64) (frame : r 5 = sp + 752#64)
    (value : (r 0).truncate 8 = 1#8) (word_ : readLE m (sp + 88#64) 4 = flags)
    (off : flags &&& 1#64 = 0) :
    CheckedArrives p ⟨verifyEntry + 324, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 408 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 752#64 ∧
      t.regs 15 = r 15 ∧ t.mem = storeLE 4 m (sp + 24#64) 0) := by
  have ex := (linkedPiece linked .start).2
  replace linked := (linkedPiece linked .start).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 324 = Piece.start.base + 324 by decide]
  x86_steps 1 linked ex room [top, value, frame, oneResult, Bool.false_eq_true, ↓reduceIte]
  have low : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
      (BitVec.truncate 32 flags) &&& 1#64)) = 0#64 := by
    clear * - off
    bv_decide
  x86_steps 2 linked ex room [frame, word_, low, beq_self_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, frame, rfl, rfl⟩

/-- Without both flags nothing is left to test. -/
theorem plainTest (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) (cell : readLE m (sp + 88#64) 4 = flags)
    (hash : readLE m (sp + 24#64) 4 = 0) (old : witnessFlag flags = 0)
    (clean : flags &&& 256#64 = 0) :
    CheckedArrives p ⟨verifyEntry + 950, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 1021 ∧ t.fsBase = fs ∧ Kept r t ∧ t.regs 12 = r 12 ∧
      Changes (spots sp [(32#64, 4), (176#64, 24)]) m t.mem ∧
      Cells t.mem sp [(176#64, 8, 0)]) := by
  have ex := (linkedPiece linked .top).2
  replace linked := (linkedPiece linked .top).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 950 = Piece.top.base + 77 by decide]
  have stored : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 flags))) &&& 2048#64)) = 0#64 := by
    simp only [witnessFlag] at old
    clear * - old
    bv_decide
  x86_steps 3 linked ex room [frame, cell, stored]
  x86_steps 1 linked ex room [frame, cell, stored, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  have low : (!BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
      (BitVec.truncate 32 0#64))) == 0#64) = false := by decide
  x86_steps 1 linked ex room [frame, hash, low, Bool.false_eq_true, ↓reduceIte]
  x86_steps 1 linked ex room [frame, hash]
  have test : (!BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64
      (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 flags) >>> 8) &&& 1#8))) ==
        0#64) = false := by
    clear * - clean
    bv_decide
  simp only [test, Bool.false_eq_true, ↓reduceIte]
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ⟨rfl, rfl, rfl⟩, rfl,
    by dsimp only; spot_changes, ?_⟩
  simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  stack_reads

end BtcLean.Impl.ISA.X86.ScriptHash
