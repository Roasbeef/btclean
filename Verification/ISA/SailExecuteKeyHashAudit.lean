import SailExecuteKeyHashExamples
import Lean

/-!
  # Dependency checks for the paired RV64 hash helper call

  Checked claims:
  * The same checked and paired states reach the pop, actual
    allocation response and helper with the second push intact.
  * The two example observations use the reached transaction and
    register values before any SHA-256 call or Script result.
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
  let root := ``KeyFixture.hash_of_weight
  let paths := ((visit env root).run {}).2
  for (caller, parts) in [
      (root, [``KeyFixture.selected_of_weight, ``KeyFixture.Selected.invoke,
        ``BtcLean.Impl.ISA.Spend.TxLimits.of_weight]),
      (``KeyFixture.Selected.invoke, [``EngineWitness.KeyHash.verifierInstalled,
        ``KeyFixture.Paired.allocate, ``KeyFixture.Requested.invoke,
        ``KeyFixture.Invoked.client, ``KeyFixture.Invoked.constructorKept,
        ``EngineWitness.KeyHash.transactionKept, ``BtcLean.Impl.ISA.Spend.TxFixture.bodyAt]),
      (``KeyFixture.Paired.hashLoaded, [``KeyFixture.handlerFetches]),
      (``KeyFixture.Paired.request, [``KeyFixture.Dispatched.items, ``KeyFixture.heapRead,
        ``PushFixture.below, ``member_access, ``Execute.hashPop, ``Execute.hashRequest]),
      (``KeyFixture.Paired.allocate, [``KeyFixture.Paired.hashLoaded,
        ``KeyFixture.Paired.request, ``Execute.HashRequest.trace,
        ``PushFixture.ordinary, ``KeyFixture.hashGap, ``paired_segment, ``Loaded.after]),
      (``KeyFixture.Requested.client, [``KeyFixture.originalRequest]),
      (``KeyFixture.Requested.typed, [``EngineWitness.KeyHash.AtRequest.typed,
        ``EngineWitness.DigestLayout.digestIn, ``EngineWitness.DigestLayout.reloadIn,
        ``KeyFixture.Requested.kept, ``PushFixture.below]),
      (``KeyFixture.Requested.saved, [``KeyFixture.Dispatched.items,
        ``Execute.HashRequest.saved, ``EngineWitness.KeyHash.AtRequest.priorSlots,
        ``KeyFixture.Requested.kept]),
      (``KeyFixture.Requested.invoke, [``KeyFixture.Requested.client,
        ``KeyFixture.Requested.typed, ``EngineWitness.KeyHash.digestRuntime,
        ``KeyFixture.heapRead, ``KeyFixture.hashProtected, ``Loaded.keep,
        ``KeyFixture.Requested.saved, ``Execute.hashInvoke,
        ``PushFixture.ordinary, ``KeyFixture.hashGap, ``paired_segment]),
      (``KeyFixture.Invoked.client, [``KeyFixture.Paired.client,
        ``KeyFixture.Requested.typed, ``EngineWitness.KeyHash.DigestCall.kept,
        ``EngineWitness.KeyHash.DigestCall.saved, ``EngineWitness.KeyHash.DigestCall.zeroed,
        ``EngineWitness.DigestLayout.codeIn]),
      (``KeyFixture.Invoked.constructorKept, [``KeyFixture.Paired.constructorKept,
        ``EngineWitness.KeyHash.DigestCall.keep, ``Execute.HashRequest.keep]),
      (``KeyFixture.HashSelected.unlocking, [``BtcLean.Impl.ISA.Spend.TxFixture.BodyAt.input]),
      (``KeyFixture.hashExamples, [``BtcLean.Impl.ISA.Spend.LegacyHashExample.all_scripts,
        ``BtcLean.Impl.ISA.Spend.LegacyHashExample.signedAll_fields,
        ``BtcLean.Impl.ISA.Spend.LegacyHashExample.invalidAll_fields])] do
    for part in parts do
      unless (env.find? caller).get!.getUsedConstantsAsSet.contains part do
        throwError "{caller} omits direct edge to {part}"
  for part in [``KeyFixture.entry, ``KeyFixture.construct, ``paired_newEngine,
      ``Execute.executePairDupHolding, ``Execute.PushReady.hash, ``Execute.hashEnter,
      ``Execute.hashAllocate, ``BtcLean.Impl.ISA.DigestInfo.rv64,
      ``EngineWitness.KeyHash.digestReply, ``EngineWitness.KeyHash.digestSpace,
      ``EngineWitness.KeyHash.FromConstructor.charge, ``EngineWitness.KeyHash.zeroDigest_at,
      ``BtcLean.Impl.ISA.Tokenizer.Keeps.mapped, ``dup_fetches, ``sailStep_agrees] do
    unless paths.contains part do throwError "{root} omits {part}"
  for part in [``EngineWitness.KeyHash.HashRunAt.request,
      ``EngineWitness.KeyHash.AtRequest.invokeHash, ``EngineWitness.KeyHash.hashHolding,
      ``EngineWitness.KeyHash.HashAt.toSha, ``BtcLean.Script.scriptCheck,
      ``KeyFixture.hashExamples] do
    if paths.contains part then throwError "{root} unexpectedly uses {part}"
  let examples := ((visit env ``KeyFixture.hashExamples).run {}).2
  for part in [root, ``KeyFixture.HashSelected.arguments, ``KeyFixture.HashSelected.unlocking] do
    unless examples.contains part do throwError "paired hash call examples omit {part}"
  logInfo m!"{root} pairs the pop, allocation request and linked Hash160 invocation."
