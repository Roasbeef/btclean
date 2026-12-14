import SailExecuteDup
import SailExecuteSplit
import Lean

/-!
  # Dependency checks for the paired RV64 OP_DUP spend

  Checked claims:
  * The concrete selected input passes through the inherited stack,
    the two linked helpers and the independent OP_DUP semantics.
  * The Sail proof covers the joined helper image and the final RET.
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
  let root := ``DupFixture.agree_of_weight
  let paths := ((visit env root).run {}).2
  for (caller, parts) in [(``DupFixture.agree, [``DupFixture.run,
        ``BtcLean.Impl.ISA.Spend.scriptCheck_dup]),
      (``DupFixture.run, [``DupFixture.machine, ``NewEngine.returns_unlessHash,
        ``paired_newEngine, ``ExecSubset.returned, ``Execute.executeDup,
        ``dup_access, ``dup_loaded, ``dup_gap, ``SplitFixture.paired_with]),
      (``DupFixture.machine, [``EngineWitness.Dup.machine, ``SplitFixture.toRAM]),
      (``Execute.executeDup, [``Execute.firstPush, ``Execute.FirstPush.switch,
        ``Execute.PushReady.dup, ``Execute.SplitStack.returnsDup])] do
    for part in parts do
      unless (env.find? caller).get!.getUsedConstantsAsSet.contains part do
        throwError "{caller} omits direct edge to {part}"
  for part in [``DupFixture.agree, ``DupFixture.entry, ``DupFixture.narrow,
      ``EngineWitness.Dup.ordered, ``EngineWitness.Dup.helper, ``EngineWitness.returnedPtrs,
      ``BtcLean.Impl.ISA.Spend.SplitFixture.entry, ``BtcLean.Impl.ISA.Spend.SplitFixture.unlocking,
      ``BtcLean.Impl.ISA.Spend.SplitFixture.locking, ``BtcLean.Impl.ISA.Spend.eval_dup,
      ``BtcLean.Impl.ISA.Spend.SequenceFixture.count_of_weight, ``PushFixture.ordinary,
      ``PushFixture.objects, ``PushFixture.stackAllocations, ``PushFixture.conversion,
      ``Execute.dispatchDup, ``Execute.dupOne, ``Execute.SplitStack.checkAt,
      ``Execute.SplitCondition.observeAt, ``Execute.PoppedStack.finish, ``Next.checked_readSlice,
      ``SplitFixture.callsFor, ``execute_fetches, ``execute_gap, ``return_fetches, ``return_gap,
      ``combined, ``dup_adjacent, ``dup_fetches, ``dup_checks, ``paired_conversion,
      ``paired_segment, ``paired_end, ``sailStep_agrees] do
    unless paths.contains part do throwError "{root} omits {part}"
  for part in [``SplitFixture.run, ``SplitFixture.machine, ``EngineWitness.Split.machine,
      ``Execute.executeSplitPush, ``Execute.PushReady.splitPush, ``ExecuteStart.constructor] do
    if paths.contains part then throwError "{root} unexpectedly uses {part}"
  logInfo m!"{root} pairs the switch, adjacent DropN and DupN helpers and both public returns."
