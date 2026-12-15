import SailVerifyDupJoint
import Lean

/-!
  # Dependencies of the paired RV64 OP_DUP spend

  Checked claims:
  * The two copies, growth, release and return use paired steps
    and explicit external calls.
  * Both RV64 Sail results and all four linked verdicts depend
    on their actual OP_DUP paths.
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
  for (root, required) in [
      (``CoreDup.copy, [``CoreSequence.checked, ``CoreSequence.bulk]),
      (``CoreSequence.fullCalls, [``CoreSequence.allocate, ``CoreSequence.transfer,
        ``CoreSequence.release, ``CoreSequence.checked]),
      (``CoreDup.run, [``CoreSequence.checked, ``CoreSequence.allocate, ``CoreDup.copy,
        ``CoreSequence.fullCalls, ``CoreSequence.release]),
      (``CoreSplit.call, [``CoreSequence.fills, ``CoreSequence.paired, ``CoreSequence.finish]),
      (``CoreDup.locking, [``CoreDup.run, ``CoreSplit.call])] do
    let direct := (env.find? root).get!.getUsedConstantsAsSet
    for part in required do
      unless direct.contains part do throwError "{root} missing direct edge to {part}"
  let root := ``CoreDup.locking
  let used := ((visit env root).run {}).2
  for part in [``CoreSequence.fills, ``CoreSequence.transfer, ``CoreSequence.finish,
      ``CoreSequence.paired, ``CoreSequence.gap, ``CoreSequence.External.keeps,
      ``VerifySequencePool.ordinary, ``ClosedImages, ``paired_segment_closed, ``paired_end_closed,
        ``sailStep_agrees] do
    unless used.contains part do throwError "{root} omits {part}"
  for part in [``CoreSplit.locking, ``CoreSequence.insertion, ``CoreSequence.place] do
    if used.contains part then throwError "{root} unexpectedly uses {part}"
  logInfo m!"{root} pairs the OP_DUP interpreter with the release of its temporary."
  let lift := ``CoreDup.liftRun
  for part in [``CoreSplit.unlocking, ``CoreDup.locking, ``CoreSequence.cleanup] do
    unless (env.find? lift).get!.getUsedConstantsAsSet.contains part do
      throwError "{lift} missing direct edge to {part}"
  let root := ``agree_dup_of_weight
  let direct := (env.find? root).get!.getUsedConstantsAsSet
  for part in [``BtcLean.Impl.ISA.Spend.DupFixture.agree_four_of_weight,
      ``DupFixture.agree_of_weight, ``CoreSplit.initial, ``CoreDup.liftRun] do
    unless direct.contains part do throwError "{root} missing direct edge to {part}"
  let used := ((visit env root).run {}).2
  for part in [``CoreSequence.initial, ``CoreSequence.fetches, ``CoreSplit.unlocking,
      ``CoreDup.locking, ``CoreSequence.cleanup, ``DupFixture.run,
      ``paired_newEngine, ``paired_conversion, ``VerifyDupFixture.agrees,
      ``VerifySequencePool.dupRuntime, ``Verify.returns_dup,
      ``Execute.returns_dup, ``BtcLean.Impl.ISA.X86.Execute.returns_dup,
      ``BtcLean.Impl.ISA.X86.Verify.returns_dup,
      ``BtcLean.Impl.ISA.X86.Verify.SequencePool.Dup.agrees,
      ``BtcLean.Impl.ISA.Spend.scriptCheck_dup] do
    unless used.contains part do throwError "{root} omits {part}"
  logInfo m!"{root} includes both paired RV64 returns and all four checked clients."
