import SailExecuteKeyVerifyExamples
import Lean

/-!
  # The paired equality rejection reaches the public caller

  Checked claims:
  * The mismatching branch traverses both runtime calls and the
    public return sequence from the paired Boolean test.
  * The two layouts are compared only in the separate agreement proof.
-/

open Lean BtcLean.Impl.ISA.RV64 BtcLean.Impl.ISA.RV64.SailCheck

private partial def visit (env : Environment) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  if let some c := env.find? n then
    for child in c.getUsedConstantsAsSet do visit env child

set_option maxRecDepth 65536 in
run_cmd do
  let env ← getEnv
  let root := ``KeyFixture.reject_of_weight
  let paths := ((visit env root).run {}).2
  for (caller, parts) in [
      (root, [``KeyFixture.verify_of_weight, ``KeyFixture.ThroughVerify.extend,
        ``KeyFixture.ThroughBoolean.locking, ``KeyFixture.Locking.reject,
        ``KeyFixture.LiteralPath.afterDispatch, ``KeyFixture.errorView,
        ``BtcLean.Impl.ISA.Spend.scriptCheck_keyHashReject,
        ``EngineWitness.KeyHash.verifierInstalled]),
      (``KeyFixture.PairedExit, [``EngineWitness.KeyHash.VerifyExit, ``PairedReturnIn,
        ``EngineWitness.KeyHash.VerifyBack]),
      (``KeyFixture.verifyReturn, [``KeyFixture.booleanReturn, ``KeyFixture.booleanLoaded,
        ``Execute.leaveVerify]),
      (``KeyFixture.verifySuccess, [``Execute.verifyMatch, ``KeyFixture.verifyReturn]),
      (``KeyFixture.PairedConcat, [``PairedIn, ``EngineWitness.KeyHash.VerifyConcat, ``Span]),
      (``KeyFixture.concatCall, [``Execute.verifyMismatch, ``KeyFixture.booleanStep,
        ``KeyFixture.booleanLoaded, ``EngineWitness.KeyHash.CheckedBit.saved]),
      (``KeyFixture.PairedConcat.reply, [``EngineWitness.KeyHash.VerifyConcat.reply]),
      (``KeyFixture.StringResponse, [``EngineWitness.KeyHash.StringData,
        ``EngineWitness.KeyHash.SpillReply, ``BtcLean.Impl.ISA.Tokenizer.MadeString, ``Span]),
      (``KeyFixture.stringResponse, [``KeyFixture.heapRead, ``KeyFixture.heapWrite,
        ``EngineWitness.KeyHash.SpillReply.write, ``EngineWitness.KeyHash.SpillReply.slots]),
      (``KeyFixture.PairedBox, [``PairedIn, ``EngineWitness.KeyHash.VerifyBox, ``Span]),
      (``KeyFixture.boxCall, [``Execute.verifyBox, ``KeyFixture.booleanStep,
        ``EngineWitness.KeyHash.verifyError_read, ``EngineWitness.KeyHash.StringReturned.read]),
      (``KeyFixture.PairedBox.reply, [``EngineWitness.KeyHash.VerifyBox.reply]),
      (``KeyFixture.BoxResponse, [``EngineWitness.KeyHash.ErrorData,
        ``EngineWitness.KeyHash.SpillReply, ``EngineWitness.respond,
        ``BtcLean.Impl.ISA.Spend.Copies, ``Span]),
      (``KeyFixture.boxResponse, [``EngineWitness.conversion, ``KeyFixture.heapRead,
        ``KeyFixture.heapWrite, ``EngineWitness.KeyHash.SpillReply.write,
        ``EngineWitness.KeyHash.SpillReply.slots]),
      (``KeyFixture.verifyFailure, [``Execute.verifyReject, ``KeyFixture.verifyReturn,
        ``EngineWitness.KeyHash.ErrorReply.read, ``EngineWitness.KeyHash.ErrorReply.typed,
        ``EngineWitness.KeyHash.ErrorReply.message]),
      (``KeyFixture.ThroughFailure, [``KeyFixture.PairedConcat,
        ``EngineWitness.KeyHash.StringReturned, ``KeyFixture.StringResponse,
        ``KeyFixture.PairedBox, ``EngineWitness.KeyHash.ErrorReply, ``KeyFixture.BoxResponse,
        ``KeyFixture.ReturnedError]),
      (``KeyFixture.FailurePath, [``KeyFixture.PairedConcat, ``KeyFixture.StringResponse,
        ``KeyFixture.PairedBox, ``KeyFixture.BoxResponse, ``KeyFixture.ReturnedError]),
      (``KeyFixture.VerifyFlow, [``KeyFixture.PairedExit, ``KeyFixture.ThroughFailure]),
      (``KeyFixture.VerifyFlow.extend, [``KeyFixture.ThroughFailure.extend]),
      (``KeyFixture.VerifyFlow.witness, [``KeyFixture.ThroughFailure.witness]),
      (``KeyFixture.VerifyPath.client, [``KeyFixture.FailurePath.client]),
      (``KeyFixture.VerifyPath.checked, [``KeyFixture.VerifyPath.client,
        ``EngineWitness.KeyHash.VerifyResult.read, ``EngineWitness.KeyHash.VerifyResult.slots]),
      (``KeyFixture.BooleanRecord.returned, [``KeyFixture.verifySuccess,
        ``KeyFixture.concatCall, ``KeyFixture.PairedConcat.reply, ``KeyFixture.stringResponse,
        ``KeyFixture.boxCall, ``KeyFixture.PairedBox.reply, ``KeyFixture.boxResponse,
        ``KeyFixture.verifyFailure, ``KeyFixture.VerifyPath.checked]),
      (``KeyFixture.ThroughBoolean.locking, [``EngineWitness.KeyHash.verifierInstalled,
        ``KeyFixture.Paired.locking]),
      (``KeyFixture.lockingReturn, [``paired_end, ``KeyFixture.liftStep]),
      (``KeyFixture.Locking.dispatchExit, [``KeyFixture.lockingReturn,
        ``Execute.leaveEqualDispatch, ``Execute.leaveOpcode,
        ``EngineWitness.KeyHash.VerifiedEqual.links]),
      (``KeyFixture.Locking.reject, [``KeyFixture.lockingReturn, ``Execute.leaveStepError,
        ``Execute.leaveLoopError, ``Execute.leaveWrapper,
        ``EngineWitness.KeyHash.EqualReturns.value]),
      (``KeyFixture.ThroughVerify, [``KeyFixture.ThroughBoolean, ``KeyFixture.VerifyFlow,
        ``EngineWitness.KeyHash.VerifiedEqual, ``KeyFixture.DispatcherExit]),
      (``KeyFixture.verify_of_weight, [``KeyFixture.boolean_of_weight,
        ``KeyFixture.ThroughBoolean.locking, ``KeyFixture.ThroughBoolean.extend,
        ``KeyFixture.BooleanRecord.returned, ``KeyFixture.VerifyFlow.extend,
        ``KeyFixture.Locking.dispatchExit, ``EngineWitness.KeyHash.EqualReturns.value]),
      (``KeyFixture.ThroughVerify.extend, [``KeyFixture.ThroughBoolean.extend,
        ``KeyFixture.VerifyFlow.extend]),
      (``KeyFixture.VerifyRun, [``KeyFixture.DigestRun, ``KeyFixture.LiteralPath,
        ``KeyFixture.EqualRecord, ``KeyFixture.BooleanRecord, ``KeyFixture.VerifyPath,
        ``EngineWitness.KeyHash.VerifiedEqual, ``KeyFixture.DispatcherExit]),
      (``KeyFixture.ThroughVerify.witness, [``KeyFixture.ThroughBoolean.witness,
        ``KeyFixture.VerifyFlow.witness]),
      (``KeyFixture.LiteralPath.afterDispatch, [
        ``EngineWitness.KeyHash.FromConstructor.throughHash,
        ``EngineWitness.KeyHash.transactionKept, ``BtcLean.Impl.ISA.Spend.TxFixture.bodyAt,
        ``EngineWitness.KeyHash.FromConstructor.moved]),
      (``KeyFixture.Rejects, [``KeyFixture.ThroughVerify, ``KeyFixture.Rejected,
        ``KeyFixture.CallerView, ``KeyFixture.ErrorView]),
      (``KeyFixture.RejectionRun, [``KeyFixture.VerifyRun, ``KeyFixture.Rejected,
        ``KeyFixture.CallerView, ``KeyFixture.ErrorView]),
      (``KeyFixture.Rejects.witness, [``KeyFixture.ThroughVerify.witness,
        ``KeyFixture.RejectionRun]),
      (``KeyFixture.errorObservation, [``BtcLean.Impl.ISA.Tokenizer.stringBytes,
        ``KeyFixture.ErrorObservation.mk]),
      (``KeyFixture.ErrorView.agree, [``KeyFixture.ErrorView.reads]),
      (``KeyFixture.stockErrorView, [``BtcLean.Impl.ISA.Spend.KeyHashFixture.RVMismatchExit,
        ``KeyFixture.errorView]),
      (``KeyFixture.RejectionRun.agree, [``KeyFixture.stockErrorView,
        ``KeyFixture.RejectionRun.view, ``KeyFixture.ErrorView.agree]),
      (``KeyFixture.RejectionAgreement, [``BtcLean.Impl.ISA.Spend.KeyHashFixture.RVRejects,
        ``BtcLean.Impl.ISA.Spend.KeyHashFixture.RVMismatchExit, ``KeyFixture.Rejects,
        ``KeyFixture.RejectionRun, ``KeyFixture.errorObservation]),
      (``KeyFixture.rejectionAgreement_of_weight, [root, ``KeyFixture.Rejects.witness,
        ``KeyFixture.RejectionRun.agree,
        ``BtcLean.Impl.ISA.Spend.KeyHashFixture.rvReject_of_weight,
        ``BtcLean.Impl.ISA.Spend.KeyHashFixture.RVRejects.witness]),
      (``KeyFixture.rejectExamples, [``KeyFixture.RejectExample,
        ``BtcLean.Impl.ISA.Spend.LegacyHashExample.signedAll_fields,
        ``BtcLean.Impl.ISA.Spend.LegacyHashExample.invalidAll_fields])] do
    for part in parts do
      unless (env.find? caller).get!.getUsedConstantsAsSet.contains part do
        throwError "{caller} omits direct edge to {part}"
  for part in [``KeyFixture.selected_of_weight, ``KeyFixture.toSha, ``KeyFixture.toWrite,
      ``KeyFixture.toSum, ``KeyFixture.measuredEqual, ``KeyFixture.boolean_of_weight,
      ``KeyFixture.popBoolean, ``KeyFixture.verifySuccess, ``KeyFixture.verifyFailure,
      ``KeyFixture.concatCall, ``KeyFixture.boxCall, ``KeyFixture.Locking.dispatchExit,
      ``KeyFixture.Locking.reject, ``KeyFixture.ThroughFailure.extend,
      ``EngineWitness.KeyHash.VerifyConcat.reply, ``EngineWitness.KeyHash.VerifyBox.reply,
      ``Execute.leaveStepError, ``Execute.leaveLoopError, ``Execute.leaveWrapper,
      ``paired_segment_closed, ``paired_end_closed, ``paired_end, ``sailStep_agrees] do
    unless paths.contains part do throwError "{root} omits {part}"
  for part in [``EngineWitness.KeyHash.equalFinishedIn,
      ``EngineWitness.KeyHash.EqualReturns.reject,
      ``EngineWitness.KeyHash.VerifiedEqual.leave, ``EngineWitness.KeyHash.TestedEqual.result,
      ``EngineWitness.KeyHash.TestedEqual.finish, ``EngineWitness.KeyHash.CheckedBit.success,
      ``EngineWitness.KeyHash.CheckedBit.concat, ``EngineWitness.KeyHash.StringReturned.box,
      ``EngineWitness.KeyHash.ErrorReply.reject, ``EngineWitness.KeyHash.verifyExit,
      ``BtcLean.Impl.ISA.Spend.KeyHashFixture.rvReject_of_weight,
      ``BtcLean.Impl.ISA.Spend.KeyHashFixture.RVRejects.witness,
      ``KeyFixture.rejectionAgreement_of_weight, ``KeyFixture.rejectExamples] do
    if paths.contains part then throwError "{root} unexpectedly uses {part}"
  let examples := ((visit env ``KeyFixture.rejectExamples).run {}).2
  for part in [root, ``KeyFixture.rejectionAgreement_of_weight, ``KeyFixture.Rejects.witness,
      ``KeyFixture.ThroughVerify.witness, ``KeyFixture.ThroughFailure.witness,
      ``KeyFixture.RejectionRun.agree, ``KeyFixture.errorObservation,
      ``KeyFixture.ErrorView.reads,
      ``BtcLean.Impl.ISA.Spend.KeyHashFixture.rvReject_of_weight,
      ``BtcLean.Impl.ISA.Spend.KeyHashFixture.RVRejects.witness,
      ``BtcLean.Impl.ISA.Spend.KeyHashBoundary.changeFirst_ne] do
    unless examples.contains part do throwError "paired examples omit {part}"
  logInfo m!"{root} pairs the mismatch through the public rejection."
