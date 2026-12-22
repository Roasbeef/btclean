import BtcLean.Impl.ISA.RV64.VerifyNullDecisionThrough

/-!
  # The locking caller above a null signature

  Checked claims:
  * The boolean stores preserve the caller and saved array through the equality decision.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open Core.SequencePool (payload)
open VerifyWitness (sp)
open Verify
open BtcLean.Script (Flags)
open KeyHash (VectorAfterPair Decided)

set_option maxRecDepth 65536

variable {m heap : Memory} {s t u v w z out call reply result : State}
  {sig hash left right : List UInt8} {flags : Flags} {signature key : Script.Token}
  {array ptr address fresh : Word} [supplied : Core.CallerMemory (BitVec 64)]
open Eval.Payload.Sequence (Registers)

/-- The original locking arguments and the saved caller survive
at the end of the branch, with position three still charged. -/
theorem decisionCallerNull
    (pair : VectorAfterPair hash [] right 0 (payload 1) array u (lockingFrame flags s w))
    (run : Decided hash [] right 0 (payload 1) array u v) :
    s.regs 10 = sp + 56 ∧ s.regs 11 = 0x3000 ∧ LockKept w.mem v.mem ∧
      Registers s.regs (child sp) (0x10000 + 25) 3 v.regs := by
  have loop := run.2.2.2.2.2.1
  obtain ⟨_, _, _, _, _, state⟩ := pair
  have before := state.preserved (t := ⟨v.pc, v.regs, u.mem⟩) rfl loop
  obtain ⟨r, dst, obj, saved, regs⟩ := before.caller
  have eq : r = s.regs := saved.1
  rw [eq] at dst obj regs
  exact ⟨dst, obj, saved.2.trans (decisionKept (u := u) run), regs⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
