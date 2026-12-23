import SailExecuteKeyExamples
import Lean

/-!
  # Dependency checks for the paired RV64 P2PKH caller

  Checked claims:
  * The selected input reaches the pinned handler via the actual
    constructor, unlocking pushes, script switch and DUP helper.
  * The same state retains the original body and checked caller.
  * Neither a later hash response nor a verdict supplies this prefix.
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
  let root := ``KeyFixture.selected_of_weight
  let paths := ((visit env root).run {}).2
  for (caller, parts) in [
      (``KeyFixture.selected_of_weight, [``KeyFixture.selected,
        ``BtcLean.Impl.ISA.Spend.TxLimits.of_weight]),
      (``KeyFixture.selected, [``KeyFixture.run, ``EngineWitness.KeyHash.verifierInstalled,
        ``EngineWitness.KeyHash.transactionKept, ``BtcLean.Impl.ISA.Spend.TxFixture.bodyAt,
        ``BtcLean.Impl.ISA.Spend.SplitFixture.unlockingIn,
        ``BtcLean.Impl.ISA.Spend.SplitFixture.lockingIn, ``KeyFixture.Paired.client,
        ``EngineWitness.KeyHash.HashRunAt.handler]),
      (``KeyFixture.run, [``KeyFixture.construct, ``KeyFixture.Constructed.dispatch,
        ``KeyFixture.Dispatched.paired]),
      (``KeyFixture.construct, [``KeyFixture.machine, ``NewEngine.returns_unlessHash,
        ``paired_newEngine, ``execute_safe, ``execute_loaded]),
      (``KeyFixture.machine, [``EngineWitness.DigestLayout.setupIn,
        ``EngineWitness.DigestLayout.imageIn, ``SplitFixture.toRAM]),
      (``KeyFixture.Constructed.duplicate, [``KeyFixture.machine, ``KeyFixture.frame,
        ``KeyFixture.helper, ``dup_access, ``ExecSubset.returned,
        ``Execute.executePairDupHolding, ``PushFixture.conversion]),
      (``KeyFixture.Constructed.dispatch, [``KeyFixture.Constructed.duplicate,
        ``Execute.PushReady.hash]),
      -- The ordinary pair and switch wrappers share the same initial switch proof.
      (``Execute.executePairDupHolding, [``Execute.executeInitialPairDupHolding]),
      (``Execute.executeInitialPairDupHolding, [``Execute.executeInitialSwitchDupHolding]),
      (``Execute.executeSwitchDupHolding, [``Execute.executeInitialSwitchDupHolding]),
      (``Execute.executeInitialSwitchDupHolding, [``Execute.executeInitialSwitchHolding,
        ``Execute.PushItems.lastInitial]),
      (``Execute.PushReady.hash, [``Execute.PushReady.readHandler,
        ``Execute.ReadPath.hash, ``Execute.ReadPath.atHash]),
      (``KeyFixture.Constructed.loaded, [``KeyFixture.helper, ``return_text, ``dup_loaded]),
      (``KeyFixture.Dispatched.paired, [``KeyFixture.Constructed.loaded,
        ``PushFixture.ordinary, ``dup_gap, ``paired_conversion, ``paired_segment, ``Loaded.after]),
      (``KeyFixture.Paired.client, [``KeyFixture.liftReturn,
        ``KeyFixture.Dispatched.items, ``KeyFixture.allowed]),
      (``KeyFixture.Selected.client, [``KeyFixture.Paired.client]),
      (``KeyFixture.examples, [``BtcLean.Impl.ISA.Spend.LegacyHashExample.signedAll_fields,
        ``BtcLean.Impl.ISA.Spend.LegacyHashExample.invalidAll_fields])] do
    for part in parts do
      unless (env.find? caller).get!.getUsedConstantsAsSet.contains part do
        throwError "{caller} omits direct edge to {part}"
  for part in [``KeyFixture.entry, ``KeyFixture.liftStep, ``KeyFixture.within,
      ``EngineWitness.DigestLayout.codeIn, ``EngineWitness.returnedPtrs,
      ``BtcLean.Impl.ISA.Spend.SplitFixture.entryIn, ``PushFixture.objects,
      ``PushFixture.stackAllocations, ``Execute.executePairDupHolding,
      ``Execute.executeInitialPairDupHolding, ``Execute.executeInitialSwitchDupHolding,
      ``Execute.executeInitialSwitchHolding, ``Execute.dispatchDup,
      ``Execute.dupOne, ``Execute.CountedDispatch.hash, ``Next.checked_readSlice,
      ``execute_fetches, ``execute_gap, ``return_fetches, ``return_gap, ``combined,
      ``dup_adjacent, ``dup_fetches, ``sailStep_agrees] do
    unless paths.contains part do throwError "{root} omits {part}"
  for part in [``EngineWitness.KeyHash.toHashAt, ``EngineWitness.KeyHash.HashRunAt.request,
      ``Execute.hashRequest, ``BtcLean.Script.scriptCheck, ``KeyFixture.examples] do
    if paths.contains part then throwError "{root} unexpectedly uses {part}"
  let examples := ((visit env ``KeyFixture.examples).run {}).2
  for part in [root, ``KeyFixture.Paired.entry] do
    unless examples.contains part do throwError "paired P2PKH examples omit {part}"
  logInfo m!"{root} pairs the selected caller through the charged OP_HASH160 dispatch."
