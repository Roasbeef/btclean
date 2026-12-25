import BtcLean.Impl.ISA.X86.ScriptHashExitCode
import BtcLean.Impl.ISA.X86.ScriptHashProgram
import BtcLean.Impl.ISA.X86.ScriptHashTest

/-!
  # The tests of the locking script in VerifyScript on x86-64

  After both scripts VerifyScript asks for a witness program, if the flags
  allow one, and for a script hash.

  Checked claims:
  * Both functions get the locking script.
  * A script hash leads to the redeem script.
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

variable {p : Permissions} {m : Memory} {fs sp flags lock : Word}
  {r : Nat → Word} {f : Flags}

/-- The witness flag of the verification flags. -/
abbrev witnessFlag (flags : Word) : Word := flags &&& 2048#64

/-- The flag for a script hash is set. -/
private theorem hashOn : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) &&&
    BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) == 0#64) = false := by decide

/-- The witness program is cleared and the witness flag is stored. -/
theorem testStart (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) (cell : readLE m (sp + 88#64) 4 = flags)
    (hash : readLE m (sp + 24#64) 4 = 1) :
    CheckedArrives p ⟨verifyEntry + 950, r, f, m, fs⟩ (fun t =>
      t.pc = (if witnessFlag flags = 0 then verifyEntry + 1458 else verifyEntry + 1791) ∧
      t.fsBase = fs ∧ Kept r t ∧ t.regs 12 = r 12 ∧
      Changes (spots sp [(32#64, 4), (176#64, 24)]) m t.mem ∧
      Cells t.mem sp [(32#64, 4, witnessFlag flags), (176#64, 8, 0)]) := by
  have ex := (linkedPiece linked .top).2
  replace linked := (linkedPiece linked .top).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 950 = Piece.top.base + 77 by decide]
  have stored : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 flags))) &&& 2048#64)) = witnessFlag flags := by
    simp only [witnessFlag]
    bv_decide
  have cells {a b c : Word} : Cells (storeLE 4 (storeLE 8 (storeLE 8 (storeLE 8 m (sp + 192#64) a)
      (sp + 176#64) b) (sp + 184#64) c) (sp + 32#64) (witnessFlag flags)) sp
      [(32#64, 4, witnessFlag flags), (176#64, 8, b)] := by
    simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    stack_reads
    exact ⟨by simp only [witnessFlag]; bv_decide, trivial⟩
  x86_steps 3 linked ex room [frame, cell, stored]
  by_cases off : witnessFlag flags = 0#64
  · have test : (witnessFlag flags == 0#64) = true := by simpa using off
    x86_steps 1 linked ex room [frame, cell, stored, test, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte]
    have one : (!BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
        (BitVec.truncate 32 1#64))) == 0#64) = true := by decide
    x86_steps 1 linked ex room [frame, hash, one, ↓reduceIte]
    simp only [off, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ⟨rfl, rfl, rfl⟩, rfl,
      by dsimp only; spot_changes, off ▸ cells⟩
  · have test : (witnessFlag flags == 0#64) = false := by simpa using off
    x86_steps 1 linked ex room [frame, cell, stored, test, Bool.not_false, ↓reduceIte]
    simp only [off, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ⟨rfl, rfl, rfl⟩, rfl,
      by dsimp only; spot_changes, cells⟩

/-- Without the witness flag there was no witness program. -/
theorem testPlain (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) :
    CheckedArrives p ⟨verifyEntry + 1458, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 1465 ∧ t.fsBase = fs ∧ Kept r t ∧ t.regs 12 = r 12 ∧
      t.mem = storeLE 1 m (sp + 8#64) 0) := by
  have ex := (linkedPiece linked .test).2
  replace linked := (linkedPiece linked .test).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 1458 = Piece.test.base + 0 by decide]
  x86_steps 1 linked ex room [frame] 7
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩

/-- The call that tests for a witness program. -/
theorem programCall (linked : Linked p m) (room : StackRoom p 68560 768 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 752#64) (cell : readLE m (sp + 56#64) 8 = lock) :
    CheckedArrives p ⟨verifyEntry + 1791, r, f, m, fs⟩ (fun t =>
      Calling sp fs r (storeLE 8 m (sp + 16#64) (sp + 176#64)) programEntry (verifyEntry + 1827)
        t ∧ t.regs 7 = lock) := by
  have ex := (linkedPiece linked .program).2
  replace linked := (linkedPiece linked .program).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 1791 = Piece.program.base + 0 by decide]
  x86_steps 2 linked ex room [top, frame, cell]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl,
    by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl⟩

/-- The locking script is not a witness program. -/
theorem programReturn (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (frame : r 5 = sp + 752#64) (value : r 0 = 0) (hash : readLE m (sp + 24#64) 4 = 1) :
    CheckedArrives p ⟨verifyEntry + 1827, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 1465 ∧ t.fsBase = fs ∧ Kept r t ∧ t.regs 12 = r 12 ∧
      t.mem = storeLE 1 m (sp + 8#64) 0) := by
  have ex := (linkedPiece linked .program).2
  replace linked := (linkedPiece linked .program).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 1827 = Piece.program.base + 36 by decide]
  x86_steps 1 linked ex room [frame, value, hash]
  have low : BitVec.truncate 8 0#64 = 0#8 := rfl
  x86_steps 1 linked ex room [frame, value, hash, low, zeroResult, ↓reduceIte]
  have one : (!BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
      (BitVec.truncate 32 1#64))) == 0#64) = true := by decide
  x86_steps 1 linked ex room [frame, hash, one, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩

/-- The call that tests for a script hash. -/
theorem hashCall (linked : Linked p m) (room : StackRoom p 68560 768 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 752#64) (cell : readLE m (sp + 56#64) 8 = lock) :
    CheckedArrives p ⟨verifyEntry + 1465, r, f, m, fs⟩ (fun t =>
      Calling sp fs r (storeLE 8 m (sp + 16#64) (sp + 176#64)) hashEntry (verifyEntry + 1491)
        t ∧ t.regs 7 = lock) := by
  have ex := (linkedPiece linked .test).2
  replace linked := (linkedPiece linked .test).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 1465 = Piece.test.base + 7 by decide]
  x86_steps 2 linked ex room [top, frame, cell]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl,
    by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl⟩

/-- The locking script is a script hash. -/
theorem hashReturn (linked : Linked p m) (value : (r 0).truncate 8 = 1#8) :
    CheckedArrives p ⟨verifyEntry + 1491, r, f, m, fs⟩ (fun t =>
      t.pc = verifyEntry + 2104 ∧ t.fsBase = fs ∧ (∀ j, t.regs j = r j) ∧ t.mem = m) := by
  have ex := (linkedPiece linked .test).2
  replace linked := (linkedPiece linked .test).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 1491 = Piece.test.base + 33 by decide]
  have test : (!BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 1#8)) == 0#64) =
      true := by decide
  x86_steps 1 linked ex linked [value, test, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun _ => rfl, rfl⟩

end BtcLean.Impl.ISA.X86.ScriptHash
