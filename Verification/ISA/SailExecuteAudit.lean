import SailExecuteOverLimit
import SailExecuteReturnExample
import Lean

/-!
  # Dependency checks for the RV64 btcd push returns

  Both depth branches must use the paired constructor and linked
  dispatcher. The ordinary return must also use the real condition
  check. The first excess push must bypass that condition check.

  Checked claims:
  * Both entry results depend on the Sail step agreement proof.
  * The concrete caller return uses the general spend proof.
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
  let common := [``execute_start, ``NewEngine.returns_unlessHash,
    ``ExecuteStart.constructor, ``Execute.firstPush, ``Execute.ReadPath.push,
    ``Execute.PushAfter.loopUntil, ``Execute.PushReady.pushControl, ``Next.checked_readSlice,
    ``execute_gap, ``execute_fetches, ``paired_conversion, ``paired_segment,
    ``paired_end, ``sailStep_agrees]
  let ordinary := [``paired_constructorPushSequence, ``ExecuteStart.paired,
    ``Execute.executePushSequenceControl, ``PairedPush.finish, ``return_fetches, ``return_gap,
    ``checkpoint_condition, ``paired_answer, ``BtcLean.Impl.ISA.Spend.scriptCheck_pushSequence]
  let excess := [``ExecuteStart.pairedLimit, ``Execute.executePushLimit,
    ``PairedExcess.reject, ``depth_gap, ``depth_fetches, ``Execute.PushAfter.boxDepth,
    ``Execute.stackExcess, ``Execute.DepthCopy.finish,
    ``BtcLean.Impl.ISA.Spend.scriptCheck_pushSequenceOverLimit]
  for (root, needed, forbidden) in [
      (``paired_executeSpend, ordinary, [``PairedExcess.reject]),
      (``paired_executePushOverLimit, excess, [``paired_answer, ``PairedPush.finish]),
      (``PushFixture.returned, [``PushFixture.machine, ``PushFixture.ordinary,
        ``paired_executeSpend], [``PairedExcess.reject])] do
    let paths := ((visit env root).run {}).2
    for part in common ++ needed do
      unless paths.contains part do throwError "{root} omits {part}"
    for part in forbidden do
      if paths.contains part then throwError "{root} unexpectedly uses {part}"
    logInfo m!"{root} uses the checked constructor, linked push loop and paired return."
