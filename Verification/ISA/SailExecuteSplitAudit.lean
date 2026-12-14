import SailExecuteSplit
import SailExecuteSequence
import Lean

/-!
  # Dependency checks for the two-script RV64 Sail run

  Checked claims:
  * The weight result uses the selected slot and both supplied byte arrays.
  * The paired constructor feeds the actual script switch, final pop
    and checked return. The nil scriptSig run cannot replace that path.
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
  let root := ``SplitFixture.agree_of_weight
  let paths := ((visit env root).run {}).2
  for part in [``SplitFixture.agree, ``SplitFixture.run, ``SplitFixture.machine,
      ``SplitFixture.entry, ``EngineWitness.Split.machine, ``EngineWitness.returnedPtrs,
      ``BtcLean.Impl.ISA.Spend.SplitFixture.entry, ``BtcLean.Impl.ISA.Spend.SplitFixture.unlocking,
      ``BtcLean.Impl.ISA.Spend.SplitFixture.locking, ``BtcLean.Impl.ISA.Spend.scriptCheck_splitPush,
      ``BtcLean.Impl.ISA.Spend.SequenceFixture.count_of_weight, ``PushFixture.ordinary,
      ``PushFixture.objects, ``PushFixture.stackAllocations, ``PushFixture.conversion,
      ``NewEngine.returns_unlessHash, ``paired_newEngine, ``ExecSubset.returned,
      ``Execute.executeSplitPush, ``Execute.firstPush, ``Execute.FirstPush.switch,
      ``Execute.PushReady.splitPush, ``Execute.SplitStack.returns, ``Execute.SplitStack.check,
      ``Execute.SplitCondition.observe, ``Execute.PoppedStack.finish, ``Next.checked_readSlice,
      ``SplitFixture.paired_return, ``execute_fetches, ``execute_gap,
      ``return_fetches, ``return_gap, ``paired_conversion, ``paired_segment,
      ``paired_end, ``sailStep_agrees] do
    unless paths.contains part do throwError "{root} omits {part}"
  for part in [``SequenceFixture.agree, ``ExecuteStart.constructor, ``paired_executeSpend] do
    if paths.contains part then throwError "{root} unexpectedly uses {part}"
  logInfo m!"{root} pairs both script pushes, the switch and both public returns."
