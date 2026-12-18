import SailExecuteKeyVerifyCaller

/-!
  # The equality result reaches Step

  The saved dispatcher and opcode links come from this same
  handler entry. Neither epilogue modifies the verifier's memory.

  Checked claims:
  * The actual two interface words survive both paired returns.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (old)
open PushFixture (ram below)
open Execute (dispatchBase leaveEqualDispatch leaveOpcode SavedCalls)
open EngineWitness.KeyHash (EqualCall VerifiedEqual EqualReturns)

set_option maxRecDepth 65536

variable {m stringScratch boxScratch : Memory} {i : Nat} {sig h : List UInt8}
  {signature key : Script.Token} {s out u v y w : State}

/-- Both interpreter epilogues use their original links and
reach Step on the same checked and paired state. -/
def DispatcherExit (y result : State) : Prop :=
  EqualReturns y result ∧ ∃ x,
    PairedReturnIn ram DupImages y (· = x) ∧ x.pc = btcdRV64ExecuteOpcodeBase + 690 ∧
    PairedReturnIn ram DupImages x (· = result)

/-- The paired dispatcher and opcode epilogues preserve the
verifier's exact interface words all the way back to Step. -/
theorem Locking.dispatchExit (lock : Locking m i sig h)
    (done : VerifiedEqual m sig h signature key v s out u y stringScratch boxScratch)
    (call : EqualCall m i sig h signature key w v) :
    ∃ result, DispatcherExit y result := by
  have code := lock.dispatch.after done.kept
  have outer := lock.code.after done.kept
  have links := done.links call
  have loaded := lock.loaded done.kept
  obtain ⟨pc, sp, thread, _⟩ := done.result.returned
  obtain ⟨d, x, first, ret, step, caller, ptr, tg, same, left, right⟩ :=
    leaveEqualDispatch (p := policy) code.1 code.2.1 sp links.1
      (by decide) ⟨by decide, below (by decide)⟩
  rw [← pc] at first
  obtain ⟨e, z, last, endAt, exit, resume, top, g, mem, tag, obj⟩ :=
    leaveOpcode (p := policy) (r := x.regs) (m := x.mem) (sp := dispatchBase old + 104)
      (same.symm ▸ outer.1) outer.2.1 ptr (same.symm ▸ links.2)
      (by decide) ⟨by decide, below (by decide)⟩
  rw [← caller] at last
  obtain ⟨checked, before⟩ := lockingReturn (t := x) loaded ⟨d, x, first, ret, step, rfl⟩
  obtain ⟨trace, after⟩ := lockingReturn (s := x) (t := z) (same.symm ▸ loaded)
    ⟨e, z, last, endAt, exit, rfl⟩
  refine ⟨z, ⟨⟨x, checked, caller, trace⟩, resume, top, g.trans (tg.trans thread),
    mem.trans same, tag.trans left, obj.trans right, ?_⟩, x, before, caller, after⟩
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, entry⟩, _⟩ := call
  rw [mem, same]
  simp (disch := decide) only [SavedCalls, done.higher.read]
  exact entry.2.2.calls

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.Locking.dispatchExit

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
