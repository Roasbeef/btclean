import BtcLean.Impl.ISA.X86.ScriptHashCopyCode
import BtcLean.Impl.ISA.X86.ScriptHashEnterCode

/-!
  # The third EvalScript call of VerifyScript on x86-64

  VerifyScript runs the redeem script on the stack without it.

  Checked claims:
  * The arguments of the call are the stack, the redeem script and the flags.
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

variable {p : Permissions} {m : Memory} {fs sp err flags obj checker out stop : Word}
  {r : Nat → Word} {f : Flags}

/-- The third EvalScript call is prepared. -/
theorem redeemCall (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 752#64) (r15 : r 15 = err)
    (vals : Cells m sp [(48#64, 8, sp + 112#64), (24#64, 8, obj), (64#64, 8, checker),
      (88#64, 4, flags)]) :
    CheckedArrives p ⟨verifyEntry + 2524, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry ∧ t.fsBase = fs ∧ t.regs 4 = sp + 18446744073709551592#64 ∧
      t.regs 5 = sp + 752#64 ∧ t.regs 15 = err ∧ t.regs 14 = r 14 ∧ t.regs 12 = r 12 ∧
      CallRegs sp obj checker flags (sp + 560#64) t ∧
      Changes (spots sp [(18446744073709551592#64, 16), (16#64, 8), (560#64, 128)]) m t.mem ∧
      Cells t.mem sp [(18446744073709551600#64, 8, err),
        (18446744073709551592#64, 8, verifyEntry + 2647)]) := by
  have ex := (linkedPiece linked .redeem).2
  replace linked := (linkedPiece linked .redeem).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 2524 = Piece.redeem.base + 420 by decide]
  simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at vals
  obtain ⟨v48, v56, v64, v88⟩ := vals
  x86_steps 12 linked ex room [top, frame, r15, v48, v56, v64, v88]
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, frame, r15, rfl, rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, by dsimp only; spot_changes, ?_⟩
  simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true]
  stack_reads
  exact ⟨trivial, by decide⟩

/-- The third call has returned. -/
theorem redeemReturn (linked : Linked p m) (room : StackRoom p 68560 768 0 sp)
    (top : r 4 = sp + 18446744073709551600#64) (frame : r 5 = sp + 752#64) {ok : Prop}
    [Decidable ok] (value : (r 0).truncate 8 = if ok then 1#8 else 0#8)
      (first : readLE m (sp + 112#64) 8 = out)
    (last : readLE m (sp + 120#64) 8 = stop) :
    CheckedArrives p ⟨verifyEntry + 2647, r, f, m, fs⟩ (fun t =>
      t.pc = (if ok then verifyEntry + 2672 else verifyEntry + 2855) ∧ t.fsBase = fs ∧
      t.regs 4 = sp ∧ t.regs 5 = sp + 752#64 ∧ t.regs 15 = r 15 ∧ t.regs 14 = r 14 ∧
      t.regs 12 = r 12 ∧ t.regs 3 = stop ∧ t.regs 13 = out ∧ t.mem = m) := by
  have ex := (linkedPiece linked .redeem).2
  replace linked := (linkedPiece linked .redeem).1
  simp only [Piece.image] at linked ex
  rw [show verifyEntry + 2647 = Piece.redeem.base + 543 by decide]
  by_cases yes : ok
  · simp only [yes, ↓reduceIte] at value ⊢
    x86_steps 1 linked ex room [top, frame, value, first, last, oneResult, Bool.false_eq_true,
      ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, frame, rfl, rfl, rfl,
      rfl, rfl, rfl⟩
  · simp only [yes, ↓reduceIte] at value ⊢
    x86_steps 1 linked ex room [top, frame, value, first, last, zeroResult, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, frame, rfl, rfl, rfl,
      rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.ScriptHash
