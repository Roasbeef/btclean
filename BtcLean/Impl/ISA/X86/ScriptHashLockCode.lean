import BtcLean.Impl.ISA.X86.ScriptHashCopyCode
import BtcLean.Impl.ISA.X86.ScriptHashEnterCode

/-!
  # The second EvalScript call of VerifyScript on x86-64

  VerifyScript runs the locking script on the stack that the unlocking
  script has left.

  Checked claims:
  * The arguments of the call are the stack, the locking script and the flags.
  * After the call its verdict decides between the test of the top element
    and the release of the storage.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter (Linked evalEntry)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp err flags lock checker out stop : Word}
  {r : Nat → Word} {f : Flags}

/-- The second EvalScript call is prepared. -/
theorem lockCall (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 752#64) (r15 : r 15 = err)
    (vals : Cells m sp [(48#64, 8, sp + 112#64), (56#64, 8, lock), (64#64, 8, checker),
      (88#64, 4, flags)]) :
    CheckedArrives p ⟨verifyEntry + 408, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry ∧ t.fsBase = fs ∧ t.regs 4 = sp + 18446744073709551592#64 ∧
      t.regs 5 = sp + 752#64 ∧ t.regs 15 = err ∧
      CallRegs sp lock checker flags (sp + 432#64) t ∧
      Changes (spots sp [(18446744073709551592#64, 16), (432#64, 128)]) m t.mem ∧
      Cells t.mem sp [(18446744073709551600#64, 8, err),
        (18446744073709551592#64, 8, verifyEntry + 523)]) := by
  have ex := (linkedPiece linked .lock).2
  replace linked := (linkedPiece linked .lock).1
  simp only [Piece.image] at linked ex
  simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at vals
  obtain ⟨v48, v56, v64, v88⟩ := vals
  rw [show verifyEntry + 408 = Piece.lock.base + 0 by decide]
  x86_steps 11 linked ex room [top, frame, r15, v48, v56, v64, v88]
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, frame, r15,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, by dsimp only; spot_changes, ?_⟩
  simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true]
  stack_reads
  exact ⟨trivial, by decide⟩

/-- The second call has returned. -/
theorem lockReturn (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (top : r 4 = sp + 18446744073709551600#64) (frame : r 5 = sp + 752#64) {ok : Prop}
    [Decidable ok] (value : r 0 = if ok then 1 else 0) (first : readLE m (sp + 112#64) 8 = out)
    (last : readLE m (sp + 120#64) 8 = stop) :
    CheckedArrives p ⟨verifyEntry + 523, r, f, m, fs⟩ (fun t =>
      t.pc = (if ok then verifyEntry + 550 else verifyEntry + 1216) ∧ t.fsBase = fs ∧
      t.regs 4 = sp ∧ t.regs 5 = sp + 752#64 ∧ t.regs 15 = r 15 ∧ t.regs 3 = stop ∧
      t.regs 13 = out ∧ t.regs 12 = (if ok then 1 else 0) ∧ t.mem = m) := by
  have ex := (linkedPiece linked .lock).2
  replace linked := (linkedPiece linked .lock).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 523 = Piece.lock.base + 115 by decide]
  by_cases yes : ok
  · simp only [yes, ↓reduceIte] at value ⊢
    x86_steps 1 linked ex room [top, frame, value, first, last, oneResult, Bool.false_eq_true,
      ↓reduceIte] 142
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, frame, rfl, rfl, rfl,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 by decide, rfl⟩
  · simp only [yes, ↓reduceIte] at value ⊢
    x86_steps 1 linked ex room [top, frame, value, first, last, zeroResult, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, frame, rfl, rfl, rfl,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 by decide, rfl⟩

end BtcLean.Impl.ISA.X86.ScriptHash
