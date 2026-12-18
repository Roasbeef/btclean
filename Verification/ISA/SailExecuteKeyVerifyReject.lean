import SailExecuteKeyVerifyDispatch

/-!
  # The paired public error return from Execute

  On mismatch, the original Step, loop and Execute links propagate
  the two error words without changing the selected memory.

  Checked claims:
  * The measured dispatch result reaches the original caller
    with the linked error table, error 21 and its message.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open PushFixture (ram below)
open EngineWitness (separate high)
open EngineWitness.KeyHash (VerifiedEqual EqualReturns EqualRejected)
open Execute (leaveStepError leaveLoopError leaveWrapper)

set_option maxRecDepth 65536

variable {m stringScratch boxScratch : Memory} {i : Nat} {sig h : List UInt8}
  {signature key : Script.Token} {s out u v y result : State}

/-- The Step, loop and Execute returns form a paired path ending
at the same error result as the ordinary caller proof. -/
def Rejected (m : Memory) (result final : State) : Prop :=
  EqualRejected m result final ∧
    ∃ a b, PairedReturnIn ram DupImages result (· = a) ∧
      a.pc = btcdRV64ExecuteLoopBase + 40 ∧ PairedReturnIn ram DupImages a (· = b) ∧
      b.pc = btcdRV64ExecuteBase + 60 ∧ PairedReturnIn ram DupImages b (· = final)

/-- On mismatch every link returns through paired instructions.
The same typed error, object and message reach the public caller. -/
theorem Locking.reject (lock : Locking m i sig h) (run : EqualReturns y result)
    (done : VerifiedEqual m sig h signature key v s out u y stringScratch boxScratch)
    (different : Hash160.hash160 key.data ≠ h)
    (table : Text.Mapped btcdRV64ErrorITabBase btcdRV64ErrorITab m) :
    ∃ final, Rejected m result final := by
  have value := run.value done.result
  rw [ite_eq_right different] at value
  obtain ⟨fail, ptr, err, bytes⟩ := value
  obtain ⟨_, pc, top, thread, mem, _, _, link, next, _, saved, _⟩ := run
  have kept := done.kept
  rw [← mem] at kept
  have method := lock.images.method.after kept
  have loop := lock.images.loop.after kept
  have wrapper := lock.images.wrapper.after kept
  obtain ⟨p, a, first, ret, step, dest, sp, g, heap, tag, obj⟩ :=
    leaveStepError (p := policy) method.1 method.2.1 fail top (by simpa using link) (by decide)
      ⟨by decide, below (by decide)⟩
  rw [← pc] at first
  obtain ⟨q, b, second, last, exit, entry, stack, tg, same, tab, data⟩ :=
    leaveLoopError (p := policy) (m := a.mem) (heap.symm ▸ loop.1) loop.2.1 tag sp
      (heap.symm ▸ next) (by decide) ⟨by decide, below (by decide)⟩
  change a.pc = btcdRV64ExecuteLoopBase + 40 at dest
  rw [← dest] at second
  have stable := same.trans heap
  obtain ⟨r, final, wrapperPath, decoded, back, addr, rsp, tp, endMem, left, right⟩ :=
    leaveWrapper (p := policy) (m := b.mem) (stable.symm ▸ wrapper.1) wrapper.2.1 stack
      (stable.symm ▸ saved) (by decide) ⟨by decide, below (by decide)⟩
  change b.pc = btcdRV64ExecuteBase + 60 at entry
  rw [← entry] at wrapperPath
  have returned := endMem.trans stable
  have errorTable := left.trans tab
  have reference := right.trans (data.trans obj)
  have loaded := lock.loaded kept
  obtain ⟨check, one⟩ := lockingReturn (t := a) loaded ⟨p, a, first, ret, step, rfl⟩
  obtain ⟨loopRun, two⟩ := lockingReturn (s := a) (t := b) (heap.symm ▸ loaded)
    ⟨q, b, second, last, exit, rfl⟩
  obtain ⟨wrapperRun, three⟩ := lockingReturn (s := b) (t := final) (stable.symm ▸ loaded)
    ⟨r, final, wrapperPath, decoded, back, rfl⟩
  refine ⟨final, ⟨⟨a, b, check, dest, loopRun, entry, wrapperRun⟩, addr, rsp,
    tp.trans (tg.trans (g.trans thread)), errorTable, reference.trans ptr,
    ?_, ?_, ?_, ?_, returned, returned.symm ▸ kept⟩, a, b, one, dest, two, entry, three⟩
  · rw [errorTable]; decide
  · rw [returned]
    exact kept.mapped (high (by decide) (by decide +kernel))
      (separate (by decide) (by decide +kernel) (by decide)) table
  · rw [returned, reference]
    exact err
  rw [returned]
  exact bytes

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.Locking.reject

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
