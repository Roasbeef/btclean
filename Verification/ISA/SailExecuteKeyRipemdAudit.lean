import SailExecuteKeyRipemdExamples
import Lean

/-!
  # Dependencies of the paired RV64 HASH160 return

  Checked claims:
  * The actual receiver, digest publication and five paired returns
    preserve the original caller and its measured stack view.
  * Each example obtains its witness from the same checked path.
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
  let root := ``KeyFixture.keyDigest_of_weight
  let paths := ((visit env root).run {}).2
  for (caller, parts) in [
      (root, [``KeyFixture.digest_of_weight, ``KeyFixture.ThroughDigest.extend,
        ``KeyFixture.Resumed.reads]),
      (``KeyFixture.digest_of_weight, [``KeyFixture.write_of_weight, ``KeyFixture.sumReached,
        ``EngineWitness.KeyHash.SumAt.finish, ``KeyFixture.WriteSelected.publish,
        ``BtcLean.Impl.ISA.Spend.TxLimits.of_weight]),
      (``KeyFixture.sumReached, [``EngineWitness.KeyHash.WriteAt.finish, ``KeyFixture.toSum,
        ``KeyFixture.Summing.client]),
      (``KeyFixture.toSum, [``Execute.invokeSum, ``Execute.shaClearBytes_framed,
        ``EngineWitness.KeyHash.AfterWrite.buffered, ``KeyFixture.ripemdFetches, ``oneSegment]),
      (``KeyFixture.Summing.client, [``EngineWitness.KeyHash.SumCall.request,
        ``EngineWitness.KeyHash.RipemdLive.after, ``EngineWitness.KeyHash.SumCall.effect]),
      (``KeyFixture.returnPair, [``paired_return, ``KeyFixture.textAllowed,
        ``KeyFixture.liftStep]),
      (``KeyFixture.ripemdReturn, [``Execute.returnRipemd, ``KeyFixture.ripemdFetches,
        ``KeyFixture.returnPair, ``EngineWitness.KeyHash.AfterSum.digest,
        ``EngineWitness.KeyHash.SumCall.dest]),
      (``KeyFixture.hashReturn, [``Execute.returnHash, ``KeyFixture.hashFetches,
        ``KeyFixture.returnPair, ``EngineWitness.KeyHash.AfterRipemd.digest,
        ``EngineWitness.KeyHash.HashLinks.after]),
      (``KeyFixture.publish, [``Execute.fillHashObject, ``Execute.hashRoom,
        ``Execute.storeHash, ``KeyFixture.handlerFetches, ``oneSegment,
        ``KeyFixture.heapWrite, ``KeyFixture.heapRead, ``EngineWitness.KeyHash.AfterHash.head,
        ``EngineWitness.KeyHash.HashUpdate.stack]),
      (``KeyFixture.ShaSelected.origin, [``KeyFixture.Invoked.kept]),
      (``KeyFixture.Invoked.kept, [``EngineWitness.KeyHash.DigestCall.keep,
        ``Execute.HashRequest.keep, ``Execute.shaStores_framed,
        ``EngineWitness.KeyHash.HashKept.stack]),
      (``KeyFixture.exitHash, [``Execute.leaveHashHandler, ``Execute.leaveHashDispatch,
        ``Execute.leaveOpcode, ``KeyFixture.returnPair, ``KeyFixture.handlerFetches,
        ``execute_fetches]),
      (``KeyFixture.resume, [``KeyFixture.exitHash, ``KeyFixture.HashExits.client,
        ``EngineWitness.KeyHash.HashKept.step, ``EngineWitness.KeyHash.HashReturns.after,
        ``EngineWitness.DigestLayout.reloadIn,
        ``BtcLean.Impl.ISA.Spend.SplitFixture.lockingIn]),
      (``KeyFixture.Selected.resume, [``KeyFixture.resume, ``KeyFixture.Selected.client,
        ``KeyFixture.Paired.constructorKept, ``EngineWitness.KeyHash.verifierInstalled,
        ``EngineWitness.KeyHash.FromConstructor.throughHash,
        ``EngineWitness.KeyHash.transactionKept, ``BtcLean.Impl.ISA.Spend.TxFixture.bodyAt,
        ``EngineWitness.KeyHash.FromConstructor.moved]),
      (``KeyFixture.WriteSelected.publish, [``KeyFixture.ShaSelected.origin,
        ``EngineWitness.KeyHash.AfterSum.links, ``KeyFixture.ripemdReturn,
        ``KeyFixture.hashReturn, ``KeyFixture.publish,
        ``EngineWitness.KeyHash.PlacedHash.higher, ``EngineWitness.KeyHash.HashKept.trans,
        ``KeyFixture.Selected.resume]),
      (``KeyFixture.ThroughDigest.client, [``KeyFixture.DigestResult.wrappers,
        ``KeyFixture.DigestResult.caller, ``KeyFixture.Published.place,
        ``KeyFixture.Published.stack, ``KeyFixture.Resumed.client]),
      (``KeyFixture.ThroughDigest.step, [``KeyFixture.ThroughDigest.client,
        ``EngineWitness.KeyHash.HashThroughIn.continueWith]),
      (``KeyFixture.ThroughDigest.extend, [``KeyFixture.DigestResult.caller]),
      (``KeyFixture.ThroughDigest.witness, [``KeyFixture.DigestRun,
        ``EngineWitness.KeyHash.shaReply, ``EngineWitness.KeyHash.sumReply]),
      (``KeyFixture.Resumed.reads, [``KeyFixture.DigestView, ``KeyFixture.Resumed.body,
        ``KeyFixture.Resumed.client, ``EngineWitness.KeyHash.PublishedStack.head,
        ``EngineWitness.KeyHash.PublishedStack.top,
        ``EngineWitness.KeyHash.PublishedStack.digest, ``BtcLean.Impl.ISA.ShaReply.reads]),
      (``KeyFixture.DigestRun.reads, [``KeyFixture.DigestResult.caller,
        ``KeyFixture.Resumed.reads]),
      (``KeyFixture.digestExamples, [
        ``BtcLean.Impl.ISA.Spend.LegacyHashExample.signedAll_fields,
        ``BtcLean.Impl.ISA.Spend.LegacyHashExample.invalidAll_fields,
        ``BtcLean.Impl.ISA.Spend.LegacyHashExample.all_preimages])] do
    for part in parts do
      unless (env.find? caller).get!.getUsedConstantsAsSet.contains part do
        throwError "{caller} omits direct edge to {part}"
  for part in [``KeyFixture.selected_of_weight, ``KeyFixture.Paired.allocate,
      ``KeyFixture.toSha, ``EngineWitness.KeyHash.ShaRequest.serve,
      ``EngineWitness.KeyHash.ShaAt.finish, ``KeyFixture.copySha, ``KeyFixture.toWrite,
      ``EngineWitness.KeyHash.WriteCall.reply, ``EngineWitness.KeyHash.WriteCall.buffered,
      ``EngineWitness.KeyHash.SumCall.reply, ``EngineWitness.KeyHash.SumCall.digest,
      ``EngineWitness.KeyHash.SumCall.frame, ``Execute.ripemdCopy, ``Execute.ripemdLeave,
      ``Execute.hashCopies, ``Execute.hashLeave, ``EngineWitness.KeyHash.HashKept.method,
      ``EngineWitness.KeyHash.FromConstructor.transaction, ``BtcLean.Impl.ISA.ShaReply.digest,
      ``paired_segment, ``paired_return, ``sailStep_agrees] do
    unless paths.contains part do throwError "{root} omits {part}"
  for part in [``EngineWitness.KeyHash.AfterWrite.invoke,
      ``EngineWitness.KeyHash.AfterWrite.toSum, ``EngineWitness.KeyHash.AfterSum.leave,
      ``EngineWitness.KeyHash.AfterRipemd.leave, ``EngineWitness.KeyHash.AfterHash.place,
      ``EngineWitness.KeyHash.PlacedHash.leave, ``EngineWitness.KeyHash.PlacedHash.toStep,
      ``EngineWitness.KeyHash.hashStepIn, ``EngineWitness.KeyHash.ReadyHash.push,
      ``BtcLean.Script.scriptCheck, ``KeyFixture.digestExamples] do
    if paths.contains part then throwError "{root} unexpectedly uses {part}"
  let examples := ((visit env ``KeyFixture.digestExamples).run {}).2
  for part in [root, ``KeyFixture.DigestExample, ``KeyFixture.ThroughDigest.witness,
      ``KeyFixture.DigestRun, ``KeyFixture.Resumed.reads, ``BtcLean.Impl.ISA.ShaReply.reads] do
    unless examples.contains part do throwError "paired examples omit {part}"
  logInfo m!"{root} pairs HASH160 through its measured Step return and third stack slot."
