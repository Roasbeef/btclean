import SailExecuteKeyBooleanExamples
import Lean

/-!
  # The paired Boolean proof uses the measured stack and pop

  Checked claims:
  * The result follows the compared bytes, actual allocation,
    publication, wrapper and PopBool.
  * Both examples expose a connected path for each scratch assignment.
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
  let root := ``KeyFixture.boolean_of_weight
  let paths := ((visit env root).run {}).2
  for (caller, parts) in [
      (root, [``KeyFixture.compare_of_weight, ``KeyFixture.ThroughCompare.extend,
        ``KeyFixture.booleanDecision, ``KeyFixture.BooleanRecord.view,
        ``EngineWitness.KeyHash.verifierInstalled, ``EngineWitness.DigestLayout.setupIn,
        ``EngineWitness.KeyHash.verifyFieldsIn]),
      (``KeyFixture.booleanLoaded, [``KeyFixture.booleanFetches,
        ``EngineWitness.KeyHash.EqualCode.equal, ``EngineWitness.KeyHash.EqualCode.handler,
        ``EngineWitness.KeyHash.EqualCode.verify, ``EngineWitness.KeyHash.EqualCode.pop,
        ``EngineWitness.KeyHash.EqualCode.nip, ``EngineWitness.KeyHash.EqualCode.allocateJump,
        ``EngineWitness.KeyHash.EqualCode.concatJump,
        ``EngineWitness.KeyHash.EqualCode.convJump]),
      (``KeyFixture.booleanStep, [``KeyFixture.booleanClosed, ``KeyFixture.booleanAllowed,
        ``paired_segment_closed]),
      (``KeyFixture.booleanReturn, [``KeyFixture.booleanClosed, ``KeyFixture.booleanAllowed,
        ``KeyFixture.liftStep, ``paired_end_closed]),
      (``KeyFixture.allocateTrue, [``KeyFixture.booleanLoaded, ``KeyFixture.booleanStep,
        ``Execute.equalObject, ``Execute.equalByte, ``EngineWitness.KeyHash.trueRuntime,
        ``KeyFixture.booleanProtected, ``KeyFixture.heapRead]),
      (``KeyFixture.TrueAllocated, [``PairedIn, ``NewEngine.ObjectCall, ``NewEngine.Allocated,
        ``EngineWitness.KeyHash.trueReply]),
      (``KeyFixture.booleanReady, [``KeyFixture.allocateTrue, ``Execute.unequalNil,
        ``KeyFixture.booleanStep]),
      (``KeyFixture.booleanStored, [``Execute.equalRoom, ``Execute.storeEqual,
        ``Execute.leaveEqual, ``KeyFixture.booleanReturn,
        ``EngineWitness.KeyHash.ReadyEqual.head]),
      (``KeyFixture.placeBoolean, [``KeyFixture.booleanReady, ``KeyFixture.booleanStored,
        ``EngineWitness.KeyHash.EqualStored.one, ``EngineWitness.KeyHash.EqualStored.slots,
        ``EngineWitness.KeyHash.EqualStored.links]),
      (``KeyFixture.verifyBoolean, [``Execute.callVerify, ``Execute.enterVerify,
        ``KeyFixture.booleanStep, ``KeyFixture.booleanLoaded]),
      (``KeyFixture.booleanInput, [``KeyFixture.booleanBytes,
        ``EngineWitness.KeyHash.truePointer, ``EngineWitness.KeyHash.PlacedEqual.result,
        ``EngineWitness.KeyHash.PlacedEqual.value, ``BtcLean.Script.castToBool]),
      (``KeyFixture.popBoolean, [``KeyFixture.booleanInput, ``KeyFixture.verifyBoolean,
        ``Execute.popFromStack, ``KeyFixture.booleanReturn]),
      (``KeyFixture.booleanDecision, [``KeyFixture.placeBoolean, ``KeyFixture.popBoolean,
        ``EngineWitness.KeyHash.CheckedBit.header, ``EngineWitness.KeyHash.CheckedBit.slots,
        ``EngineWitness.KeyHash.CheckedBit.kept, ``EngineWitness.KeyHash.VerifyFields.after]),
      (``KeyFixture.BooleanRecord.mk, [``KeyFixture.BooleanPath, ``KeyFixture.BooleanCall,
        ``EngineWitness.KeyHash.CheckCall, ``PairedReturnIn,
        ``EngineWitness.KeyHash.TestedEqual]),
      (``KeyFixture.BooleanRecord.view, [``KeyFixture.booleanInput,
        ``KeyFixture.BooleanRecord.test, ``BtcLean.Impl.ISA.ShaReply.reads,
        ``EngineWitness.KeyHash.TestedEqual.main]),
      (``KeyFixture.ThroughBoolean, [``KeyFixture.ThroughCompare, ``KeyFixture.BooleanRecord,
        ``EngineWitness.KeyHash.verifierMemory]),
      (``KeyFixture.ThroughBoolean.extend, [``KeyFixture.ThroughCompare.extend]),
      (``KeyFixture.ThroughBoolean.witness, [``KeyFixture.ThroughCompare.witness,
        ``KeyFixture.DigestRun, ``KeyFixture.LiteralPath, ``KeyFixture.EqualRecord,
        ``KeyFixture.BooleanRecord]),
      (``KeyFixture.booleanExamples, [``KeyFixture.BooleanExample, ``KeyFixture.changedCoin,
        ``KeyFixture.changedCoins, ``BtcLean.Impl.ISA.Spend.KeyHashBoundary.changeFirst_ne,
        ``BtcLean.Impl.ISA.Spend.LegacyHashExample.signedAll_fields])] do
    for part in parts do
      unless (env.find? caller).get!.getUsedConstantsAsSet.contains part do
        throwError "{caller} omits direct edge to {part}"
  for part in [``KeyFixture.selected_of_weight, ``KeyFixture.toSha, ``KeyFixture.toWrite,
      ``KeyFixture.toSum, ``KeyFixture.Locking.equalDispatch, ``KeyFixture.measuredEqual,
      ``Execute.equalLoop, ``Execute.equalAdvance, ``Execute.nipTop,
      ``KeyFixture.booleanClosed, ``KeyFixture.booleanFetches, ``KeyFixture.booleanStep,
      ``KeyFixture.booleanReturn, ``KeyFixture.allocateTrue,
      ``EngineWitness.KeyHash.trueReply, ``Execute.popFromStack, ``paired_segment_closed,
      ``paired_end_closed, ``sailStep_agrees] do
    unless paths.contains part do throwError "{root} omits {part}"
  for part in [``EngineWitness.KeyHash.Compared.place, ``EngineWitness.KeyHash.Compared.ready,
      ``EngineWitness.KeyHash.Compared.one, ``EngineWitness.KeyHash.PlacedEqual.test,
      ``EngineWitness.KeyHash.PlacedEqual.checkBit,
      ``EngineWitness.KeyHash.PlacedEqual.verify, ``EngineWitness.KeyHash.TestedEqual.branch,
      ``EngineWitness.KeyHash.equalDecisionIn, ``BtcLean.Script.scriptCheck,
      ``KeyFixture.booleanExamples] do
    if paths.contains part then throwError "{root} unexpectedly uses {part}"
  let examples := ((visit env ``KeyFixture.booleanExamples).run {}).2
  for part in [root, ``KeyFixture.ThroughBoolean.witness, ``KeyFixture.DigestRun,
      ``KeyFixture.LiteralPath, ``KeyFixture.EqualRecord, ``KeyFixture.BooleanRecord,
      ``KeyFixture.BooleanView, ``BtcLean.Impl.ISA.Spend.KeyHashBoundary.changeFirst] do
    unless examples.contains part do throwError "paired examples omit {part}"
  logInfo m!"{root} pairs both Boolean returns and the retained unlocking items."
