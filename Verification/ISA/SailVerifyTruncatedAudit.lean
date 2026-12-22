import SailVerifyTruncated
import Lean

/-!
  # Dependencies of the paired truncated unlocking path

  Checked claims:
  * The paired result uses the selected caller, the two concrete fills,
    the failed reader, both checked returns and the Sail retirement proof.
-/

open Lean BtcLean.Impl.ISA BtcLean.Impl.ISA.RV64 BtcLean.Impl.ISA.RV64.SailCheck
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

private partial def visit (env : Environment) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  if let some c := env.find? n then
    for child in c.getUsedConstantsAsSet do visit env child

set_option maxRecDepth 65536 in
run_cmd do
  let env ← getEnv
  for (root, required) in [
      (``CoreTruncated.paired, [``CoreSequence.paired, ``CoreSequence.gap,
        ``paired_segment_closed, ``paired_end_closed, ``VerifySequencePool.ordinary]),
      (``CoreTruncated.liftRun, [``CoreKeyHash.installed, ``CoreTruncated.paired]),
      (``CoreTruncated.agree_of_weight, [``existsTruncatedReturn_of_weight,
        ``CoreTruncated.liftRun]),
      (``existsTruncatedReturn_of_weight, [``entry, ``witness, ``masks,
        ``Core.Legacy.Loader.Entry.reads, ``Spend.TxLimits.of_weight,
        ``VerifySequencePool.fills, ``Verify.returns_badUnlock])] do
    let direct := (env.find? root).get!.getUsedConstantsAsSet
    for part in required do
      unless direct.contains part do throwError "{root} missing direct edge to {part}"
  let root := ``CoreTruncated.agree_of_weight
  let used := ((visit env root).run {}).2
  for part in [``CoreTruncated.ReturnsAfter, ``CoreSequence.fetches, ``CoreSequence.External.keeps,
      ``sailStep_agrees, ``Verify.reachSig, ``Eval.returns_malformed, ``Eval.readFailed,
      ``GetOp.checked_withRoom, ``Verify.finishFailedAt, ``Spend.scriptCheck_badUnlock,
      ``Verify.LockingRejected, ``VerifySequencePool.respond, ``Memset.Filled] do
    unless used.contains part do throwError "{root} omits {part}"
  logInfo m!"{root} pairs the selected caller through the failed read and public return."
