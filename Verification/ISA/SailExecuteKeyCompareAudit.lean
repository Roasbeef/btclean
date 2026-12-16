import SailExecuteKeyCompareExamples
import Lean

/-!
  # The measured paired RV64 equality result

  Checked claims:
  * Both pops and the actual comparison determine the returned bit.
  * Changing the commitment changes the observed register on a paired path.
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
  let root := ``KeyFixture.compare_of_weight
  let paths := ((visit env root).run {}).2
  for (caller, parts) in [
      (root, [``KeyFixture.literal_of_weight, ``KeyFixture.ThroughLiteral.extend,
        ``KeyFixture.LiteralPath.code, ``KeyFixture.compareLoaded, ``KeyFixture.firstPop,
        ``KeyFixture.secondPop, ``KeyFixture.measuredEqual, ``KeyFixture.MeasuredEqual.reads,
        ``EngineWitness.KeyHash.verifierInstalled]),
      (``KeyFixture.compareLoaded, [``KeyFixture.compareFetches,
        ``EngineWitness.KeyHash.EqualCode.compare,
        ``EngineWitness.KeyHash.EqualCode.compareJump,
        ``EngineWitness.KeyHash.EqualCode.handler, ``EngineWitness.KeyHash.EqualCode.equal,
        ``EngineWitness.KeyHash.EqualCode.nip]),
      (``KeyFixture.LiteralPath.code, [``KeyFixture.LiteralPath.call,
        ``EngineWitness.KeyHash.equalCodeIn, ``EngineWitness.KeyHash.EqualCode.after,
        ``EngineWitness.DigestLayout.guardIn]),
      (``KeyFixture.compareReturn, [``paired_end_closed, ``KeyFixture.compareClosed,
        ``KeyFixture.compareAllowed, ``KeyFixture.liftStep]),
      (``KeyFixture.comparePop, [``Execute.nipTop, ``KeyFixture.heapWrite,
        ``KeyFixture.heapRead, ``KeyFixture.compareReturn]),
      (``KeyFixture.firstPop, [``Execute.enterEqualVerify, ``Execute.enterEqual,
        ``KeyFixture.comparePop, ``paired_segment_closed, ``KeyFixture.compareClosed,
        ``KeyFixture.heapRead, ``EngineWitness.KeyHash.equalFramed]),
      (``KeyFixture.secondPop, [``Execute.secondNip, ``KeyFixture.comparePop,
        ``paired_segment_closed, ``KeyFixture.compareClosed,
        ``EngineWitness.KeyHash.beforeDigestRead, ``EngineWitness.KeyHash.beforeDigestDepth]),
      (``KeyFixture.measuredEqual, [``Execute.callMemEqual, ``Execute.memEqual,
        ``KeyFixture.compareReturn, ``paired_segment_closed, ``KeyFixture.compareClosed,
        ``EngineWitness.KeyHash.poppedAgreement, ``EngineWitness.KeyHash.compareFields]),
      (``KeyFixture.MeasuredEqual.mk, [``KeyFixture.SecondPop, ``PairedIn, ``PairedReturnIn,
        ``EngineWitness.KeyHash.Compared]),
      (``KeyFixture.MeasuredEqual.reads, [``KeyFixture.MeasuredEqual.call,
        ``KeyFixture.MeasuredEqual.result, ``EngineWitness.KeyHash.afterDigestRead,
        ``EngineWitness.KeyHash.HashItems.digest, ``BtcLean.Impl.ISA.ShaReply.reads]),
      (``KeyFixture.EqualRecord.mk, [``KeyFixture.LiteralView,
        ``EngineWitness.KeyHash.EqualCode, ``KeyFixture.MeasuredEqual,
        ``KeyFixture.CompareView]),
      (``KeyFixture.ThroughCompare, [``KeyFixture.ThroughLiteral, ``KeyFixture.EqualRecord]),
      (``KeyFixture.ThroughCompare.client, [``KeyFixture.ThroughDigest.client,
        ``EngineWitness.KeyHash.HashThroughIn.continueWith, ``KeyFixture.EqualRecord.run,
        ``KeyFixture.MeasuredEqual.result]),
      (``KeyFixture.ThroughCompare.extend, [``KeyFixture.ThroughLiteral.extend]),
      (``KeyFixture.ThroughCompare.witness, [``KeyFixture.ThroughLiteral.witness,
        ``KeyFixture.DigestRun, ``KeyFixture.LiteralPath, ``KeyFixture.EqualRecord]),
      (``KeyFixture.compareExamples, [``KeyFixture.CompareExample, ``KeyFixture.changedCoin,
        ``KeyFixture.changedCoins, ``BtcLean.Impl.ISA.Spend.KeyHashBoundary.changeFirst_ne,
        ``BtcLean.Impl.ISA.Spend.LegacyHashExample.signedAll_fields])] do
    for part in parts do
      unless (env.find? caller).get!.getUsedConstantsAsSet.contains part do
        throwError "{caller} omits direct edge to {part}"
  for part in [``KeyFixture.selected_of_weight, ``KeyFixture.Paired.allocate,
      ``KeyFixture.toSha, ``KeyFixture.toWrite, ``KeyFixture.toSum, ``KeyFixture.publish,
      ``KeyFixture.Selected.resume, ``KeyFixture.Locking.push,
      ``KeyFixture.Locking.equalDispatch, ``KeyFixture.LiteralPath.reads, ``Execute.equalLoop,
      ``Execute.equalAdvance, ``Execute.equalFour, ``KeyFixture.compareFetches,
      ``KeyFixture.compareClosed, ``KeyFixture.compareReturn, ``paired_segment_closed,
      ``paired_end_closed, ``sailStep_agrees] do
    unless paths.contains part do throwError "{root} omits {part}"
  for part in [``EngineWitness.KeyHash.EqualCall.commitment,
      ``EngineWitness.KeyHash.CommitmentRemoved.digest,
      ``EngineWitness.KeyHash.DigestRemoved.compare, ``EngineWitness.KeyHash.equalComparedIn,
      ``EngineWitness.KeyHash.operandPop, ``BtcLean.Script.scriptCheck,
      ``KeyFixture.compareExamples] do
    if paths.contains part then throwError "{root} unexpectedly uses {part}"
  let examples := ((visit env ``KeyFixture.compareExamples).run {}).2
  for part in [root, ``KeyFixture.ThroughCompare.witness, ``KeyFixture.DigestRun,
      ``KeyFixture.LiteralPath, ``KeyFixture.EqualRecord, ``KeyFixture.CompareExample,
      ``KeyFixture.CompareView, ``BtcLean.Impl.ISA.Spend.KeyHashBoundary.changeFirst] do
    unless examples.contains part do throwError "paired examples omit {part}"
  logInfo m!"{root} pairs both pops and the measured RV64 comparison through its actual return."
