import SailVerifySplitJoint
import Lean

/-!
  # Dependencies of the paired RV64 Core script switch

  Check the lift apart from any concrete transaction. The two
  interpreter calls use different insertion paths. Both return
  to the verifier before its final release loop.

  Checked claims:
  * The joint proof uses both Sail paths and all four actual callers.
  * The unlocking call inserts the first slot. The locking call
    uses the insertion path for an occupied stack.
  * The pairing uses the linked fetch and return proofs for both
    calls and for the verifier cleanup.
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
      (``CoreSplit.unlocking, [``CoreSequence.allocate, ``CoreSequence.insertion,
        ``CoreSequence.release]),
      (``CoreSplit.locking, [``CoreSequence.allocate, ``CoreSequence.place,
        ``CoreSequence.release]),
      (``CoreSplit.liftRun, [``CoreSplit.unlocking, ``CoreSplit.locking, ``CoreSequence.cleanup])] do
    let direct := (env.find? root).get!.getUsedConstantsAsSet
    for part in required do
      unless direct.contains part do throwError "{root} missing direct edge to {part}"
    let used := ((visit env root).run {}).2
    for part in [``CoreSequence.fills, ``CoreSequence.transfer, ``CoreSequence.finish,
        ``CoreSequence.paired, ``CoreSequence.gap, ``CoreSequence.External.keeps,
        ``VerifySequencePool.ordinary, ``ClosedImages, ``paired_segment_closed, ``paired_end_closed,
        ``sailStep_agrees] do
      unless used.contains part do throwError "{root} omits {part}"
    logInfo m!"{root} pairs the checked client instructions around explicit service calls."
  let root := ``agree_split_of_weight
  let direct := (env.find? root).get!.getUsedConstantsAsSet
  for part in [``BtcLean.Impl.ISA.Spend.SplitFixture.agree_four_of_weight,
      ``SplitFixture.agree_of_weight, ``CoreSplit.initial, ``CoreSplit.liftRun] do
    unless direct.contains part do throwError "{root} missing direct edge to {part}"
  let used := ((visit env root).run {}).2
  for part in [``CoreSequence.initial, ``CoreSequence.fetches, ``CoreSplit.unlocking,
      ``CoreSplit.locking, ``CoreSequence.cleanup, ``SplitFixture.paired_return,
      ``paired_newEngine, ``paired_conversion, ``VerifySplitFixture.agrees,
      ``VerifySequencePool.splitRuntime, ``Verify.returns_splitPush,
      ``Execute.returns_splitPush, ``BtcLean.Impl.ISA.X86.Execute.returns_splitPush,
      ``BtcLean.Impl.ISA.X86.Verify.returns_splitPush,
      ``BtcLean.Impl.ISA.X86.Verify.SequencePool.Split.agrees,
      ``BtcLean.Impl.ISA.Spend.scriptCheck_splitPush] do
    unless used.contains part do throwError "{root} omits {part}"
  logInfo m!"{root} includes both paired RV64 returns and all four checked clients."
