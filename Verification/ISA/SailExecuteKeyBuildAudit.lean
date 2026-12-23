import SailExecuteKeyBuildExamples
import Lean

/-!
  # The two selected record arms and the measured constructor RET

  Checked claims:
  * The original parser tag determines the copied data or the
      cleared output before the actual handler resumes.
  * Four examples witness the corresponding live fields or error.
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
  let root := ``KeyFixture.build_of_weight
  let paths := ((visit env root).run {}).2
  for (caller, parts) in [
      (root, [``KeyFixture.reply_of_weight, ``KeyFixture.ThroughReply.extend,
        ``KeyFixture.buildVerifier, ``KeyFixture.BuildPath.read]),
      (``KeyFixture.selectVerifier, [``EngineWitness.KeyHash.ParseReturned.fixed,
        ``EngineWitness.KeyHash.ParseReturned.caller,
        ``EngineWitness.KeyHash.ParserEntry.prefixFits, ``Execute.selectScript,
        ``KeyFixture.parseVerifierFetches, ``oneSegment, ``BtcLean.Impl.ISA.Spend.keyParses,
        ``BtcLean.Impl.ISA.Spend.signatureParses]),
      (``KeyFixture.buildRecord, [``Execute.clearRecord, ``Execute.clearRecord_word,
        ``Execute.recordError, ``Execute.recordFill, ``Execute.recordReturn,
        ``EngineWitness.KeyHash.recordSaved, ``KeyFixture.parseVerifierFetches,
        ``KeyFixture.returnPair]),
      (``KeyFixture.saveRecord, [``Execute.verifierSpill, ``Execute.saveVerifier_framed,
        ``Execute.verifierTransfer]),
      (``KeyFixture.clearOutput, [``KeyFixture.saveRecord, ``Execute.verifierTest,
        ``Execute.zeroVerifierRegion, ``EngineWitness.KeyHash.verifierLocal_framed]),
      (``KeyFixture.publishRecord, [``Execute.verifierTag, ``Execute.verifierPublish,
        ``EngineWitness.KeyHash.verifierTagged_framed]),
      (``KeyFixture.leaveConstructor, [``KeyFixture.publishRecord, ``Execute.verifierExit,
        ``EngineWitness.KeyHash.verifierResult_link, ``KeyFixture.returnPair,
        ``KeyFixture.newVerifierFetches]),
      (``KeyFixture.finishRecord, [``EngineWitness.KeyHash.VerifierRecord.frame,
        ``KeyFixture.clearOutput, ``KeyFixture.leaveConstructor]),
      (``KeyFixture.BuildPath, [``EngineWitness.KeyHash.VerifierSelected,
        ``KeyFixture.VerifierSteps, ``EngineWitness.KeyHash.VerifierRecord,
        ``KeyFixture.RecordReturn, ``EngineWitness.KeyHash.Constructed,
        ``KeyFixture.ConstructorReturn]),
      (``KeyFixture.buildVerifier, [``KeyFixture.selectVerifier, ``KeyFixture.buildRecord,
        ``KeyFixture.finishRecord, ``KeyFixture.BuildPath]),
      (``KeyFixture.LiveVerifier, [``KeyFixture.stackItem, ``List.dropLast,
        ``BtcLean.Script.payToPubKeyHashScript]),
      (``KeyFixture.BuildPath.payload, [``EngineWitness.KeyHash.Constructed.slices,
        ``EngineWitness.KeyHash.Constructed.filled,
        ``EngineWitness.KeyHash.Constructed.fields,
        ``EngineWitness.KeyHash.Constructed.program, ``BtcLean.Impl.ISA.ShaReply.reads]),
      (``KeyFixture.BuildPath.read, [``KeyFixture.BuildPath.payload,
        ``EngineWitness.KeyHash.Constructed.accepted,
        ``EngineWitness.KeyHash.Constructed.links,
        ``EngineWitness.KeyHash.Constructed.transaction,
        ``EngineWitness.KeyHash.Constructed.rejected,
        ``EngineWitness.KeyHash.Constructed.empty,
        ``EngineWitness.KeyHash.ParseReturned.accepted]),
      (``EngineWitness.KeyHash.Constructed.rejected,
        [``EngineWitness.KeyHash.Constructed.rejectedWith]),
      (``EngineWitness.KeyHash.Constructed.rejectedWith,
        [``EngineWitness.KeyHash.VerifierRecord.rejectedWith]),
      (``EngineWitness.KeyHash.VerifierRecord.rejectedWith,
        [``EngineWitness.KeyHash.ParseReturned.rejectedWith]),
      (``EngineWitness.KeyHash.ParseReturned.rejected,
        [``EngineWitness.KeyHash.ParseReturned.rejectedWith]),
      (``KeyFixture.ThroughBuild, [``KeyFixture.ThroughReply, ``KeyFixture.BuildPath]),
      (``KeyFixture.ThroughBuild.extend, [``KeyFixture.ThroughReply.extend,
        ``KeyFixture.BuildPath]),
      (``KeyFixture.ThroughBuild.client, [``KeyFixture.ThroughReply.client,
        ``EngineWitness.KeyHash.CheckSigThroughIn.continueWith,
        ``EngineWitness.KeyHash.Parsed.continueWith]),
      (``KeyFixture.BuildRun, [``KeyFixture.ReplyRun, ``KeyFixture.BuildPath]),
      (``KeyFixture.ThroughBuild.witness, [``KeyFixture.ThroughReply.witness,
        ``KeyFixture.BuildRun]),
      (``KeyFixture.BuildView.words, [``KeyFixture.BuildView.accepted,
        ``KeyFixture.BuildView.live, ``KeyFixture.BuildView.failed]),
      (``KeyFixture.buildExamples, [``KeyFixture.BuildExample,
        ``BtcLean.Impl.ISA.Spend.LegacyHashExample.signedAll_fields,
        ``BtcLean.Impl.ISA.Spend.LegacyHashExample.invalidAll_fields,
        ``BtcLean.Impl.ISA.Spend.LegacyHashExample.emptyAll_fields,
        ``BtcLean.Impl.ISA.Spend.LegacyHashExample.failedKeyAll_fields])] do
    for part in parts do
      unless (env.find? caller).get!.getUsedConstantsAsSet.contains part do
        throwError "{caller} omits direct edge to {part}"
  for part in [``KeyFixture.selected_of_weight, ``KeyFixture.measuredEqual,
      ``KeyFixture.Locking.checkDispatch, ``KeyFixture.CheckPath.operands,
      ``KeyFixture.parserCalls, ``KeyFixture.ParsePath.branch,
      ``EngineWitness.KeyHash.parseReply, ``KeyFixture.parserReturn, ``Execute.selectScript,
      ``Execute.recordError, ``Execute.recordFill, ``Execute.recordReturn,
      ``Execute.zeroVerifierRegion, ``Execute.verifierPublish, ``Execute.verifierExit,
      ``EngineWitness.KeyHash.Constructed.transaction,
      ``EngineWitness.KeyHash.Constructed.fields, ``EngineWitness.KeyHash.Constructed.program,
      ``EngineWitness.KeyHash.Constructed.empty,
      ``EngineWitness.KeyHash.Constructed.rejectedWith,
      ``EngineWitness.KeyHash.VerifierRecord.rejectedWith,
      ``EngineWitness.KeyHash.ParseReturned.rejectedWith,
      ``BtcLean.Impl.ISA.Spend.verifyEncoded_of_failed_parse, ``KeyFixture.returnPair,
      ``paired_segment, ``paired_return, ``sailStep_agrees] do
    unless paths.contains part do throwError "{root} omits {part}"
  for part in [``EngineWitness.KeyHash.ParseReturned.choose,
      ``EngineWitness.KeyHash.VerifierSelected.record,
      ``EngineWitness.KeyHash.VerifierRecord.construct,
      ``EngineWitness.KeyHash.Emptied.returns, ``EngineWitness.KeyHash.verifierConstructed,
      ``EngineWitness.KeyHash.Constructed.resume, ``EngineWitness.KeyHash.verifierCopied,
      ``BtcLean.Script.scriptCheck, ``KeyFixture.buildExamples] do
    if paths.contains part then throwError "{root} unexpectedly uses {part}"
  let examples := ((visit env ``KeyFixture.buildExamples).run {}).2
  for part in [root, ``KeyFixture.ThroughReply.witness, ``KeyFixture.ThroughBuild.witness,
      ``KeyFixture.BuildView.words, ``KeyFixture.BuildRun, ``KeyFixture.ReplyRun,
      ``KeyFixture.BuildPath.read, ``KeyFixture.ParserReplies.witness] do
    unless examples.contains part do throwError "paired examples omit {part}"
  logInfo m!"{root} pairs both returned records before ECDSA verification."
