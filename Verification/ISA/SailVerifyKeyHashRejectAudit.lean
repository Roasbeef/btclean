import SailVerifyKeyHashRejectExample
import Lean

/-!
  # Dependencies of the paired RV64 mismatch return

  Checked claims:
  * The reached Boolean controls the reader release, interpreter
    return, stack cleanup and public return.
  * The mixed and maximum examples use actual compared operands
    and the original selected clear-flags Script rule.
-/

open Lean BtcLean.Impl.ISA BtcLean.Impl.ISA.RV64 BtcLean.Impl.ISA.RV64.SailCheck
open BtcLean.Impl.ISA.RV64.VerifySplitFixture

private partial def visit (env : Environment) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  if let some c := env.find? n then
    for child in c.getUsedConstantsAsSet do visit env child

set_option maxRecDepth 65536 in
run_cmd do
  let env ← getEnv
  for (root, required) in [
      (``CoreKeyHash.prepare, [``CoreSequence.checked, ``KeyHash.BooleanReady,
        ``VerifySequencePool.respond]),
      (``CoreKeyHash.decision, [``CoreSequence.paired, ``CoreSequence.checked,
        ``CoreKeyHash.prepare, ``KeyHash.decisionTarget]),
      (``CoreKeyHash.failure, [``CoreKeyHash.deleteAt, ``CoreSequence.finish,
        ``CoreSequence.paired, ``CoreSequence.checked]),
      (``CoreKeyHash.RejectedAt, [``CoreSequence.PairedPath, ``CoreSequence.PairedRun,
        ``KeyHash.Decided, ``KeyHash.EqualFailure, ``Verify.ThroughStack, ``GetOp.Restored]),
      (``CoreKeyHash.RejectedAt.exit, [``CoreKeyHash.RejectedAt, ``KeyHash.MismatchExit]),
      (``CoreKeyHash.liftReject, [``CoreKeyHash.liftOperands,
        ``CoreKeyHash.ThroughOperands.extend, ``CoreKeyHash.decision, ``CoreKeyHash.failure,
        ``CoreSequence.cleanup]),
      (``CoreKeyHash.Rejected.witness, [``CoreKeyHash.ThroughOperands.witness,
        ``CoreKeyHash.Observed, ``CoreKeyHash.RejectedAt.exit]),
      (``CoreKeyHash.mismatch, [``KeyHash.reject, ``CoreKeyHash.liftReject,
        ``BtcLean.Script.scriptCheck]),
      (``CoreKeyHash.changed, [``CoreKeyHash.liftReject, ``CoreKeyHash.Rejected.witness,
        ``Spend.KeyHashBoundary.changeFirst_ne]),
      (``CoreKeyHash.mixed, [``CoreKeyHash.changed, ``Spend.KeyHashBoundary.mixed_rejections]),
      (``CoreKeyHash.maximum, [``CoreKeyHash.changed,
        ``Spend.KeyHashBoundary.maximum_rejections])] do
    let direct := (env.find? root).get!.getUsedConstantsAsSet
    for part in required do
      unless direct.contains part do throwError "{root} missing direct edge to {part}"
  for root in [``CoreKeyHash.mismatch, ``CoreKeyHash.mixed, ``CoreKeyHash.maximum] do
    let used := ((visit env root).run {}).2
    for part in [``CoreKeyHash.liftReject, ``CoreKeyHash.failure, ``CoreKeyHash.decision,
        ``CoreKeyHash.liftOperands, ``CoreKeyHash.compareAt, ``CoreKeyHash.remove,
        ``CoreKeyHash.liftHash, ``CoreKeyHash.liftWrite, ``CoreSequence.interpreter,
        ``CoreSequence.cleanup, ``CoreSequence.finish, ``CoreSequence.release,
        ``paired_segment_closed, ``paired_end_closed, ``sailStep_agrees, ``KeyHash.reject,
        ``Spend.scriptCheck_keyHashReject, ``KeyHash.AfterPair.choose,
        ``KeyHash.Decided.failure, ``KeyHash.failComparison, ``KeyHash.EqualFailure.finish,
        ``KeyHash.EqualFailure.start, ``KeyHash.EqualFailure.empty, ``KeyHash.AtCompare.test,
        ``Memcmp.Reply.zero] do
      unless used.contains part do throwError "{root} omits {part}"
    logInfo m!"{root} pairs the selected mismatch through both checked returns."
