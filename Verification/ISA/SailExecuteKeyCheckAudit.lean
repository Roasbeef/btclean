import SailExecuteKeyCheckExamples
import SailExecuteKeyVerifyPublic
import Lean

/-!
  # Paired CHECKSIG entry follows the matching comparison

  Checked claims:
  * The final dispatch starts from the successful verifier and
    retains the selected transaction and both measured pushes.
  * Both examples include concrete handler entries for every
      preceding scratch choice.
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
  let root := ``KeyFixture.check_of_weight
  let paths := ((visit env root).run {}).2
  for (caller, parts) in [
      (root, [``KeyFixture.verify_of_weight, ``KeyFixture.ThroughBoolean.locking,
        ``KeyFixture.ThroughVerify.extend, ``KeyFixture.LiteralPath.check,
        ``KeyFixture.CheckPath.reads]),
      (``KeyFixture.Locking.checkReady, [``KeyFixture.Locking.advance,
        ``EngineWitness.KeyHash.EqualReturns.after,
        ``EngineWitness.KeyHash.CheckReady.nextByte, ``EngineWitness.KeyHash.lockingContextIn,
        ``Execute.priorSlots_index, ``Execute.PushControl.ordinalStore]),
      (``KeyFixture.Locking.checkDispatch, [``Execute.PushReady.checkSig,
        ``KeyFixture.readPath, ``KeyFixture.handlerFrame, ``paired_segment]),
      (``KeyFixture.CheckPath.mk, [``KeyFixture.Advanced, ``EngineWitness.KeyHash.CheckReady,
        ``PairedIn, ``EngineWitness.KeyHash.CheckSigCall, ``KeyFixture.CallerView,
        ``EngineWitness.KeyHash.CheckSigCode]),
      (``KeyFixture.LiteralPath.check, [``KeyFixture.Locking.checkReady,
        ``KeyFixture.Locking.checkDispatch, ``KeyFixture.LiteralPath.afterDispatch,
        ``EngineWitness.KeyHash.verifierInstalled,
        ``EngineWitness.KeyHash.FromConstructor.index,
        ``EngineWitness.KeyHash.FromConstructor.checkSig,
        ``EngineWitness.KeyHash.transactionKept,
        ``EngineWitness.KeyHash.FromConstructor.moved,
        ``BtcLean.Impl.ISA.Spend.TxFixture.bodyAt,
        ``EngineWitness.KeyHash.CheckSigCall.loadedIn]),
      (``KeyFixture.stackItem, [``BtcLean.Impl.ISA.ShaReply.argument]),
      (``KeyFixture.stackItem_eq, [``KeyFixture.stackItem, ``BtcLean.Impl.ISA.ShaReply.reads,
        ``Execute.PushItem]),
      (``KeyFixture.CheckPath.reads, [``KeyFixture.stackItem_eq,
        ``KeyFixture.CheckPath.caller, ``KeyFixture.CheckPath.call]),
      (``KeyFixture.ThroughCheck, [``KeyFixture.ThroughVerify, ``KeyFixture.CheckPath]),
      (``KeyFixture.ThroughCheck.witness, [``KeyFixture.ThroughVerify.witness,
        ``KeyFixture.CheckPath]),
      (``KeyFixture.ThroughCheck.extend, [``KeyFixture.ThroughVerify.extend]),
      (``KeyFixture.ThroughCheck.client, [``KeyFixture.ThroughDigest.client,
        ``KeyFixture.VerifyFlow.witness, ``KeyFixture.CheckPath.code,
        ``EngineWitness.KeyHash.CheckSigThroughIn]),
      (``KeyFixture.checkExamples, [``KeyFixture.CheckExample,
        ``BtcLean.Impl.ISA.Spend.LegacyHashExample.signedAll_fields,
        ``BtcLean.Impl.ISA.Spend.LegacyHashExample.invalidAll_fields])] do
    for part in parts do
      unless (env.find? caller).get!.getUsedConstantsAsSet.contains part do
        throwError "{caller} omits direct edge to {part}"
  for part in [``KeyFixture.selected_of_weight, ``KeyFixture.toSha, ``KeyFixture.toWrite,
      ``KeyFixture.toSum, ``KeyFixture.measuredEqual, ``KeyFixture.popBoolean,
      ``KeyFixture.verifySuccess, ``KeyFixture.Locking.dispatchExit,
      ``KeyFixture.Locking.checkReady, ``KeyFixture.Locking.checkDispatch,
      ``KeyFixture.stackItem_eq, ``BtcLean.Impl.ISA.Spend.TxFixture.bodyAt,
      ``Execute.PushReady.checkSig, ``paired_segment, ``paired_end, ``sailStep_agrees] do
    unless paths.contains part do throwError "{root} omits {part}"
  for part in [``EngineWitness.KeyHash.EqualReturns.advanceStore,
      ``EngineWitness.KeyHash.CheckReady.dispatch, ``EngineWitness.KeyHash.checkSigHolding,
      ``EngineWitness.KeyHash.checkSigLoadedIn, ``EngineWitness.KeyHash.checkSigDispatchIn,
      ``KeyFixture.Locking.reject, ``KeyFixture.reject_of_weight,
      ``BtcLean.Script.scriptCheck, ``KeyFixture.checkExamples] do
    if paths.contains part then throwError "{root} unexpectedly uses {part}"
  let examples := ((visit env ``KeyFixture.checkExamples).run {}).2
  for part in [root, ``KeyFixture.ThroughCheck.witness, ``KeyFixture.ThroughVerify.witness,
      ``KeyFixture.CheckPath, ``KeyFixture.CheckView, ``KeyFixture.DigestRun,
      ``KeyFixture.BooleanRecord, ``KeyFixture.stackItem] do
    unless examples.contains part do throwError "paired examples omit {part}"
  logInfo m!"{root} pairs the original pushes through the final CHECKSIG call."
