import SailExecuteKeyLiteralExamples
import Lean

/-!
  # Dependencies of the RV64 locking operands

  Checked claims:
  * The paired loop and handler entry carry the original slot reads.
  * The examples use the weighted spend with a changed commitment.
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
  let root := ``KeyFixture.literal_of_weight
  let paths := ((visit env root).run {}).2
  for (caller, parts) in [
      (root, [``KeyFixture.digest_of_weight, ``KeyFixture.ThroughDigest.extend,
        ``KeyFixture.Resumed.literal, ``KeyFixture.LiteralPath.reads,
        ``BtcLean.Impl.ISA.Spend.TxLimits.of_weight]),
      (``KeyFixture.Paired.locking, [``KeyFixture.machine, ``dup_loaded, ``return_text,
        ``KeyFixture.helper, ``execute_returned]),
      (``KeyFixture.Locking.advance, [``Execute.PushAfter.nextStep,
        ``KeyFixture.Locking.loaded, ``Execute.returnedFrame, ``paired_end, ``paired_segment,
        ``KeyFixture.liftStep]),
      (``KeyFixture.Locking.ready, [``KeyFixture.Locking.advance, ``Execute.priorSlots_index,
        ``EngineWitness.KeyHash.DigestAt.advance,
        ``EngineWitness.KeyHash.FromConstructor.index]),
      (``KeyFixture.Locking.push, [``Execute.PushReady.pushEffects,
        ``EngineWitness.KeyHash.expectedRead,
        ``EngineWitness.KeyHash.FromConstructor.commitment,
        ``EngineWitness.KeyHash.DigestAt.push, ``KeyFixture.Locking.loaded, ``paired_segment]),
      (``KeyFixture.Locking.equalDispatch, [``KeyFixture.Locking.advance,
        ``Execute.PushReady.equalVerify, ``KeyFixture.Locking.loaded, ``paired_segment,
        ``KeyFixture.readPath, ``KeyFixture.handlerFrame,
        ``EngineWitness.KeyHash.FromConstructor.charge,
        ``EngineWitness.KeyHash.PushedHash.operands]),
      (``KeyFixture.Resumed.literal, [``KeyFixture.Paired.locking, ``KeyFixture.Locking.ready,
        ``KeyFixture.Locking.push, ``KeyFixture.Locking.equalDispatch,
        ``EngineWitness.KeyHash.verifierInstalled, ``EngineWitness.KeyHash.transactionKept,
        ``BtcLean.Impl.ISA.Spend.TxFixture.bodyAt,
        ``EngineWitness.KeyHash.FromConstructor.moved]),
      (``KeyFixture.LiteralPath.mk, [``KeyFixture.Advanced, ``EngineWitness.KeyHash.ReadyHash,
        ``EngineWitness.KeyHash.PushedHash, ``EngineWitness.KeyHash.EqualCall,
        ``EngineWitness.KeyHash.FromConstructor, ``BtcLean.Impl.ISA.Spend.TxFixture.BodyAt,
        ``PairedIn]),
      (``KeyFixture.LiteralPath.reads, [``KeyFixture.LiteralPath.call,
        ``KeyFixture.LiteralPath.body, ``KeyFixture.LiteralView,
        ``EngineWitness.KeyHash.HashItems.third, ``EngineWitness.KeyHash.HashItems.digest,
        ``BtcLean.Impl.ISA.ShaReply.reads]),
      (``KeyFixture.ThroughLiteral, [``KeyFixture.ThroughDigest, ``KeyFixture.LiteralPath]),
      (``KeyFixture.ThroughLiteral.extend, [``KeyFixture.ThroughDigest.extend]),
      (``KeyFixture.ThroughLiteral.client, [``KeyFixture.ThroughDigest.client,
        ``EngineWitness.KeyHash.HashThroughIn.continueWith, ``KeyFixture.LiteralPath.call]),
      (``KeyFixture.ThroughLiteral.witness, [``KeyFixture.ThroughDigest.witness,
        ``KeyFixture.DigestRun, ``KeyFixture.LiteralPath]),
      (``KeyFixture.LiteralView, [``BtcLean.Impl.ISA.Spend.TxFixture.BodyAt,
        ``BtcLean.Impl.ISA.ShaReply.argument,
        ``BtcLean.Impl.ISA.StackPush.slot]),
      (``KeyFixture.literalExamples, [``KeyFixture.LiteralExample, ``KeyFixture.changedCoin,
        ``KeyFixture.changedCoins, ``BtcLean.Impl.ISA.Spend.KeyHashBoundary.changeFirst_ne,
        ``BtcLean.Impl.ISA.Spend.LegacyHashExample.signedAll_fields])] do
    for part in parts do
      unless (env.find? caller).get!.getUsedConstantsAsSet.contains part do
        throwError "{caller} omits direct edge to {part}"
  for part in [``KeyFixture.selected_of_weight, ``KeyFixture.Paired.allocate,
      ``KeyFixture.toSha, ``KeyFixture.toWrite, ``KeyFixture.toSum, ``KeyFixture.publish,
      ``KeyFixture.Selected.resume, ``EngineWitness.KeyHash.SumCall.digest,
      ``EngineWitness.KeyHash.FromConstructor.transaction, ``Execute.PushAfter.nextStep,
      ``KeyFixture.LiteralView, ``paired_segment, ``paired_end, ``paired_return,
      ``sailStep_agrees] do
    unless paths.contains part do throwError "{root} omits {part}"
  for part in [``EngineWitness.KeyHash.AfterPublication.advanceStore,
      ``EngineWitness.KeyHash.ReadyHash.pushHolding,
      ``EngineWitness.KeyHash.PushedHash.dispatchHolding,
      ``EngineWitness.KeyHash.equalDispatchIn, ``BtcLean.Script.scriptCheck,
      ``KeyFixture.literalExamples] do
    if paths.contains part then throwError "{root} unexpectedly uses {part}"
  let examples := ((visit env ``KeyFixture.literalExamples).run {}).2
  for part in [root, ``KeyFixture.ThroughLiteral.witness, ``KeyFixture.DigestRun,
      ``KeyFixture.LiteralPath, ``KeyFixture.LiteralExample, ``KeyFixture.LiteralView,
      ``BtcLean.Impl.ISA.Spend.KeyHashBoundary.changeFirst] do
    unless examples.contains part do throwError "paired examples omit {part}"
  logInfo m!"{root} pairs the literal push and both measured operands at OP_EQUALVERIFY entry."
