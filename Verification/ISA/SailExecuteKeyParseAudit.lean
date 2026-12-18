import SailExecuteKeyParseExamples
import Lean

/-!
  # Both encoding returns precede the original key request

  Checked claims:
  * Both encoding helpers return through the paired value parser.
  * Four inputs reach the service with the original key, shortened
    signature, transaction and method byte.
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
  let root := ``KeyFixture.parse_of_weight
  let paths := ((visit env root).run {}).2
  for (caller, parts) in [
      (root, [``KeyFixture.operands_of_weight, ``KeyFixture.ThroughOperands.extend,
        ``KeyFixture.OperandPath.parseKey, ``KeyFixture.ParsePath.reads]),
      (``KeyFixture.OperandPath.receiver, [``KeyFixture.OperandPath.context,
        ``KeyFixture.OperandPath.fixed, ``KeyFixture.OperandPath.body,
        ``KeyFixture.OperandPath.active, ``EngineWitness.KeyHash.FromConstructor.scripts,
        ``EngineWitness.KeyHash.VerifierReceiver]),
      (``KeyFixture.parserCalls, [``Execute.callParser, ``Execute.callValueParser,
        ``KeyFixture.newVerifierFetches, ``KeyFixture.parseVerifierFetches, ``oneSegment,
        ``KeyFixture.textAllowed, ``KeyFixture.ParserCalls]),
      (``KeyFixture.ParserCalls, [``PairedIn, ``singleImageFamily,
        ``BtcLean.Impl.ISA.SpendImages.btcdRV64NewBaseSigVerifier,
        ``BtcLean.Impl.ISA.SpendImages.btcdRV64ParseBaseSigVerifier]),
      (``KeyFixture.OperandPath.enterParser, [``KeyFixture.OperandPath.receiver,
        ``KeyFixture.parserCalls, ``EngineWitness.KeyHash.ParserPath.inputs,
        ``EngineWitness.KeyHash.ParserPath.flags, ``EngineWitness.KeyHash.ParserPath.fixed,
        ``EngineWitness.KeyHash.transactionKept, ``BtcLean.Impl.ISA.Spend.TxFixture.bodyAt]),
      (``KeyFixture.methodAccess, [``KeyFixture.firstPayloadBound,
        ``EngineWitness.KeyHash.ParserSlice.lastOffset,
        ``EngineWitness.KeyHash.BaseVerifier.signatureWords, ``PushFixture.below]),
      (``KeyFixture.encodingCall, [``KeyFixture.methodAccess,
        ``EngineWitness.KeyHash.ParserSlice.method, ``Execute.callEncoding,
        ``KeyFixture.parseValuesFetches, ``oneSegment, ``KeyFixture.textAllowed]),
      (``KeyFixture.enterEncoding, [``KeyFixture.encodingCall,
        ``EngineWitness.KeyHash.encodingKept,
        ``EngineWitness.KeyHash.ParserSlice.checkedPrefix,
        ``EngineWitness.KeyHash.transactionKept, ``BtcLean.Impl.ISA.Spend.TxFixture.bodyAt]),
      (``KeyFixture.checkHelper, [``Execute.PolicySite.returns, ``KeyFixture.heapRead,
        ``KeyFixture.policyFetches, ``KeyFixture.returnPair,
        ``EngineWitness.KeyHash.CheckedPolicy.frame,
        ``EngineWitness.KeyHash.EncodingState.after]),
      (``KeyFixture.policySteps, [``KeyFixture.checkHelper, ``Execute.policyNext,
        ``Execute.policyParse, ``KeyFixture.parseValuesFetches, ``oneSegment,
        ``KeyFixture.textAllowed, ``KeyFixture.PolicySteps]),
      (``KeyFixture.PolicySteps, [``PairedReturn, ``KeyFixture.ValueSteps,
        ``BtcLean.Impl.ISA.SpendImages.btcdRV64CheckSignatureEncoding,
        ``BtcLean.Impl.ISA.SpendImages.btcdRV64CheckPubKeyEncoding]),
      (``KeyFixture.ParsePath.mk, [``KeyFixture.ParserCalls, ``KeyFixture.ValueSteps,
        ``KeyFixture.PolicySteps, ``EngineWitness.KeyHash.KeyParserEntry]),
      (``KeyFixture.OperandPath.parseKey, [``KeyFixture.OperandPath.enterParser,
        ``KeyFixture.enterEncoding, ``KeyFixture.policySteps,
        ``EngineWitness.KeyHash.ParserSlice.afterPolicy,
        ``EngineWitness.KeyHash.transactionKept, ``BtcLean.Impl.ISA.Spend.TxFixture.bodyAt]),
      (``KeyFixture.ParseView, [``EngineWitness.KeyHash.ParseRequest,
        ``BtcLean.Impl.ISA.ShaReply.argument, ``BtcLean.Impl.ISA.Spend.TxFixture.BodyAt,
        ``List.dropLast]),
      (``KeyFixture.ParsePath.reads, [``KeyFixture.ParsePath.entry,
        ``EngineWitness.KeyHash.KeyParserEntry.request,
        ``EngineWitness.KeyHash.EncodingState.saved,
        ``EngineWitness.KeyHash.ParserSlice.lastOffset, ``BtcLean.Impl.ISA.ShaReply.reads]),
      (``KeyFixture.ThroughParse, [``KeyFixture.ThroughOperands, ``KeyFixture.ParsePath]),
      (``KeyFixture.ThroughParse.witness, [``KeyFixture.ThroughOperands.witness,
        ``KeyFixture.ParsePath]),
      (``KeyFixture.ThroughParse.extend, [``KeyFixture.ThroughOperands.extend]),
      (``KeyFixture.ThroughParse.client, [``KeyFixture.ThroughOperands.client,
        ``EngineWitness.KeyHash.CheckSigThroughIn.continueWith, ``KeyFixture.ParsePath.entry]),
      (``KeyFixture.parseExamples, [``KeyFixture.ParseExample,
        ``BtcLean.Impl.ISA.Spend.LegacyHashExample.signedAll_fields,
        ``BtcLean.Impl.ISA.Spend.LegacyHashExample.invalidAll_fields,
        ``BtcLean.Impl.ISA.Spend.LegacyHashExample.emptyAll_fields,
        ``BtcLean.Impl.ISA.Spend.LegacyHashExample.failedKeyAll_fields])] do
    for part in parts do
      unless (env.find? caller).get!.getUsedConstantsAsSet.contains part do
        throwError "{caller} omits direct edge to {part}"
  for part in [``KeyFixture.selected_of_weight, ``KeyFixture.toSha, ``KeyFixture.toWrite,
      ``KeyFixture.toSum, ``KeyFixture.measuredEqual, ``KeyFixture.popBoolean,
      ``KeyFixture.verifySuccess, ``KeyFixture.Locking.checkDispatch,
      ``KeyFixture.CheckPath.operands, ``KeyFixture.popOperand, ``KeyFixture.invokeBase,
      ``KeyFixture.parserCalls, ``KeyFixture.ParsePath.reads,
      ``EngineWitness.KeyHash.KeyParserEntry.request, ``KeyFixture.encodingCall,
      ``KeyFixture.methodAccess, ``KeyFixture.checkHelper, ``KeyFixture.policySteps,
      ``Execute.callParser, ``Execute.callValueParser, ``Execute.callEncoding,
      ``Execute.PolicySite.returns, ``Execute.policyNext, ``Execute.policyParse,
      ``KeyFixture.returnPair, ``EngineWitness.KeyHash.transactionKept, ``paired_segment,
      ``paired_return, ``sailStep_agrees] do
    unless paths.contains part do throwError "{root} omits {part}"
  for part in [``EngineWitness.KeyHash.verifierParser,
      ``EngineWitness.KeyHash.verifierEncoding, ``EngineWitness.KeyHash.verifierKey,
      ``EngineWitness.KeyHash.VerifierContext.invoke,
      ``EngineWitness.KeyHash.ParserEntry.encoding,
      ``EngineWitness.KeyHash.EncodingState.check,
      ``EngineWitness.KeyHash.EncodingEntry.parseKey, ``EngineWitness.KeyHash.checkedPolicy,
      ``KeyFixture.Locking.reject, ``BtcLean.Script.scriptCheck, ``KeyFixture.parseExamples] do
    if paths.contains part then throwError "{root} unexpectedly uses {part}"
  let examples := ((visit env ``KeyFixture.parseExamples).run {}).2
  for part in [root, ``KeyFixture.ThroughParse.witness, ``KeyFixture.ThroughOperands.witness,
      ``KeyFixture.ThroughCheck.witness, ``KeyFixture.DigestRun, ``KeyFixture.CheckPath,
      ``KeyFixture.OperandPath, ``KeyFixture.ParsePath, ``KeyFixture.ParseView,
      ``BtcLean.Impl.ISA.ShaReply.argument] do
    unless examples.contains part do throwError "paired examples omit {part}"
  logInfo m!"{root} pairs both encoding returns and reaches the measured key request."
