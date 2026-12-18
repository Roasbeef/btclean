import SailExecuteKeyOperandExamples
import Lean

/-!
  # Both CHECKSIG pops precede the measured verifier invocation

  Checked claims:
  * The linked operand path reaches both helpers and the two
    object clears under the original paired permissions.
  * Both examples reach the constructor with their actual inputs.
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
  let root := ``KeyFixture.operands_of_weight
  let paths := ((visit env root).run {}).2
  for (caller, parts) in [
      (root, [``KeyFixture.check_of_weight, ``KeyFixture.ThroughCheck.extend,
        ``KeyFixture.CheckPath.operands, ``KeyFixture.OperandPath.reads]),
      (``KeyFixture.operandLoaded, [``EngineWitness.KeyHash.CheckSigCode.handler,
        ``EngineWitness.KeyHash.CheckSigCode.nip, ``KeyFixture.checkSigFetches,
        ``return_fetches]),
      (``KeyFixture.operandStep, [``KeyFixture.operandAllowed, ``KeyFixture.operandGap,
        ``paired_segment]),
      (``KeyFixture.operandReturn, [``KeyFixture.operandAllowed, ``KeyFixture.operandGap,
        ``KeyFixture.liftStep, ``paired_end]),
      (``KeyFixture.popOperand, [``Execute.nipTop, ``KeyFixture.heapRead,
        ``KeyFixture.heapWrite, ``KeyFixture.operandReturn]),
      (``KeyFixture.OperandCall, [``PairedReturnIn, ``PairedIn, ``KeyFixture.operandPolicy]),
      (``KeyFixture.popKey, [``KeyFixture.popOperand, ``KeyFixture.operandLoaded,
        ``KeyFixture.operandStep, ``Execute.enterCheckSig,
        ``EngineWitness.KeyHash.checkSigFramed]),
      (``KeyFixture.popSignature, [``KeyFixture.popOperand, ``KeyFixture.operandLoaded,
        ``KeyFixture.operandStep, ``Execute.callSignaturePop,
        ``EngineWitness.KeyHash.beforeSignature_read,
        ``EngineWitness.KeyHash.beforeSignature_depth]),
      (``KeyFixture.selectBase, [``Execute.saveSignature, ``Execute.selectLegacy,
        ``EngineWitness.KeyHash.CheckSigPopped.legacy,
        ``EngineWitness.KeyHash.CheckSigPopped.saved,
        ``BtcLean.Impl.ISA.Spend.PushSequence.bounds]),
      (``KeyFixture.prepareBase, [``Execute.clearObject, ``Execute.nextVerifier,
        ``Execute.signatureSaved_framed]),
      (``KeyFixture.invokeBase, [``KeyFixture.selectBase, ``KeyFixture.prepareBase,
        ``Execute.callBaseVerifier, ``EngineWitness.KeyHash.Prepared.keyWords,
        ``KeyFixture.operandStep]),
      (``KeyFixture.OperandPath.mk, [``KeyFixture.OperandCall,
        ``EngineWitness.KeyHash.CheckSigPopped, ``EngineWitness.KeyHash.KeyRemoved,
        ``EngineWitness.KeyHash.VerifierContext, ``EngineWitness.KeyHash.FromConstructor,
        ``BtcLean.Impl.ISA.Spend.TxFixture.BodyAt]),
      (``KeyFixture.CheckPath.operands, [``KeyFixture.popKey, ``KeyFixture.popSignature,
        ``KeyFixture.invokeBase, ``EngineWitness.KeyHash.BaseVerifier.context,
        ``EngineWitness.KeyHash.BaseVerifier.fixed, ``EngineWitness.KeyHash.BaseVerifier.kept,
        ``EngineWitness.KeyHash.CheckSigPopped.main,
        ``EngineWitness.KeyHash.FromConstructor.moved,
        ``EngineWitness.KeyHash.verifierInstalled]),
      (``KeyFixture.OperandPath.reads, [``KeyFixture.OperandPath.context,
        ``EngineWitness.KeyHash.VerifierContext.publicKey,
        ``EngineWitness.KeyHash.VerifierContext.signature,
        ``EngineWitness.KeyHash.BaseVerifier.publicKey,
        ``EngineWitness.KeyHash.BaseVerifier.signatureWords,
        ``BtcLean.Impl.ISA.ShaReply.reads]),
      (``KeyFixture.ThroughOperands, [``KeyFixture.ThroughCheck, ``KeyFixture.OperandPath]),
      (``KeyFixture.ThroughOperands.witness, [``KeyFixture.ThroughCheck.witness,
        ``KeyFixture.OperandPath]),
      (``KeyFixture.ThroughOperands.extend, [``KeyFixture.ThroughCheck.extend]),
      (``KeyFixture.ThroughOperands.client, [``KeyFixture.ThroughCheck.client,
        ``EngineWitness.KeyHash.CheckSigThroughIn.continueWith,
        ``EngineWitness.KeyHash.VerifierContext]),
      (``KeyFixture.operandExamples, [``KeyFixture.OperandExample,
        ``BtcLean.Impl.ISA.Spend.LegacyHashExample.signedAll_fields,
        ``BtcLean.Impl.ISA.Spend.LegacyHashExample.invalidAll_fields])] do
    for part in parts do
      unless (env.find? caller).get!.getUsedConstantsAsSet.contains part do
        throwError "{caller} omits direct edge to {part}"
  for part in [``KeyFixture.selected_of_weight, ``KeyFixture.toSha, ``KeyFixture.toWrite,
      ``KeyFixture.toSum, ``KeyFixture.measuredEqual, ``KeyFixture.popBoolean,
      ``KeyFixture.verifySuccess, ``KeyFixture.Locking.checkDispatch,
      ``KeyFixture.checkSigFetches, ``halfword_join, ``KeyFixture.popOperand,
      ``KeyFixture.operandReturn, ``KeyFixture.operandStep, ``Execute.enterCheckSig,
      ``Execute.callSignaturePop, ``Execute.nipTop, ``Execute.clearObject,
      ``Execute.saveSignature, ``Execute.selectLegacy, ``Execute.nextVerifier,
      ``Execute.callBaseVerifier, ``EngineWitness.KeyHash.BaseVerifier.contents,
      ``EngineWitness.KeyHash.transactionKept, ``paired_segment, ``paired_end,
      ``sailStep_agrees] do
    unless paths.contains part do throwError "{root} omits {part}"
  for part in [``EngineWitness.KeyHash.CheckSigCall.removeKey,
      ``EngineWitness.KeyHash.KeyRemoved.removeSignature,
      ``EngineWitness.KeyHash.CheckSigPopped.select,
      ``EngineWitness.KeyHash.LegacyReady.prepare,
      ``EngineWitness.KeyHash.CheckSigPopped.invoke, ``EngineWitness.KeyHash.baseVerifierIn,
      ``EngineWitness.KeyHash.baseVerifierHolding,
      ``EngineWitness.KeyHash.verifierTransaction, ``KeyFixture.Locking.reject,
      ``BtcLean.Script.scriptCheck, ``KeyFixture.operandExamples] do
    if paths.contains part then throwError "{root} unexpectedly uses {part}"
  let examples := ((visit env ``KeyFixture.operandExamples).run {}).2
  for part in [root, ``KeyFixture.ThroughOperands.witness, ``KeyFixture.ThroughCheck.witness,
      ``KeyFixture.ThroughVerify.witness, ``KeyFixture.DigestRun, ``KeyFixture.CheckPath,
      ``KeyFixture.OperandPath, ``KeyFixture.OperandView,
      ``BtcLean.Impl.ISA.ShaReply.argument] do
    unless examples.contains part do throwError "paired examples omit {part}"
  logInfo m!"{root} pairs both pops and the live signature verifier arguments."
