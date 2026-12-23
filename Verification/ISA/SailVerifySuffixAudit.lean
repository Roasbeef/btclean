import SailVerifySuffixBoundary
import Lean

/-!
  # Dependencies for the paired RV64 truncated suffix

  Checked claims:
  * The paired result uses the same installed memory, deterministic
    responses, checked final read and two return instructions.
  * The verifier proof executes the checked branch at offset 224 and
    the destructor beginning at offset 424.
  * The selected boundary uses both constructors and both Core returns.
-/

open Lean BtcLean.Impl.ISA BtcLean.Impl.ISA.RV64 BtcLean.Impl.ISA.RV64.SailCheck
open BtcLean.Impl.ISA.RV64.VerifySplitFixture
open private CoreSequence.destroy from SailVerifySequenceReturn

private partial def visit (env : Environment) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  if let some c := env.find? n then
    for child in c.getUsedConstantsAsSet do visit env child

set_option maxRecDepth 65536 in
run_cmd do
  let env ← getEnv
  for (root, required) in [
      (``SuffixBoundary.reject, [``FullSuffix.agree_four_of_weight, ``SuffixBoundary.limits,
        ``Spend.Malformed.SuffixObserved.readbacks]),
      (``FullSuffix.agree_four_of_weight, [``FullSuffix.liftRun,
        ``Spend.Malformed.agree_suffix_four_of_weight]),
      (``Spend.Malformed.agree_suffix_four_of_weight, [``Spend.Malformed.both_of_weight,
        ``Full.suffix,
        ``X86.Verify.SequencePool.Full.suffix]),
      (``FullSuffix.liftRun, [``FullTruncated.installed, ``CoreSequence.fills,
        ``CoreSequence.reached,
        ``paired_segment_closed, ``CoreSequence.release,
        ``CoreSequence.paired, ``CoreSequence.destroy, ``CoreSequence.finish]),
      (``Full.suffix, [``Flagged.entry, ``Flagged.witness, ``Flagged.masks,
        ``Core.FullUnlock.loaded, ``Full.suffixReturn]),
      (``Full.suffixReturn, [``Verify.reachSig, ``Full.suffixSetup, ``VerifySequencePool.fills,
        ``VerifySequencePool.suffixRuntime, ``VerifySequencePool.releases,
        ``VerifySequenceFixture.releases, ``Eval.Payload.Suffix.returns_suffix,
        ``Verify.TruncatedSuffix.finishFailed]),
      (``Eval.Payload.Suffix.returns_suffix, [``Eval.Payload.Suffix.toFailure,
        ``Eval.Payload.Suffix.failedRead, ``Eval.Payload.Suffix.finish]),
      (``Eval.Payload.Suffix.toFailure, [``Eval.Payload.Suffix.loop, ``Eval.Payload.insert,
        ``Eval.Payload.Sequence.firstAdvance]),
      (``Eval.Payload.Suffix.loop, [``Eval.Payload.Sequence.Current.read,
        ``Eval.Payload.Sequence.Current.insert]),
      (``Eval.Payload.Suffix.failedRead, [``Eval.Payload.readAgain]),
      (``Eval.Payload.Suffix.finish, [``Eval.recordFailedRead, ``Eval.Payload.returns_released]),
      (``Verify.TruncatedSuffix.finishFailed, [``Verify.TruncatedSuffix.failedUnlock,
        ``Verify.TruncatedSuffix.finishMain]),
      (``Verify.TruncatedSuffix.finishMain, [``Verify.Pending.firstFrom,
        ``Verify.Pending.finish])] do
    let direct := (env.find? root).get!.getUsedConstantsAsSet
    for part in required do
      unless direct.contains part do throwError "{root} missing direct edge to {part}"
  for (root, required) in [
      (``SuffixBoundary.reject, [``FullSuffix.liftRun, ``Full.suffix,
        ``X86.Verify.SequencePool.Full.suffix, ``Spend.Malformed.both_of_weight,
        ``Verify.TruncatedSuffix.failedUnlock, ``Verify.TruncatedSuffix.finishMain,
        ``sailStep_agrees, ``paired_end_closed]),
      (``FullSuffix.liftRun, [``CoreSequence.gap, ``CoreSequence.fetches,
        ``CoreSequence.External.keeps, ``paired_end_closed, ``sailStep_agrees]),
      (``Full.suffix, [``Core.FullUnlock.keep, ``VerifySequencePool.respond,
        ``Full.suffixResources, ``VerifySequencePool.runtime, ``GetOp.checked_withRoom,
        ``Verify.TruncatedSuffix.failedUnlock, ``Verify.TruncatedSuffix.finishMain])] do
    let used := ((visit env root).run {}).2
    for part in required do
      unless used.contains part do throwError "{root} omits {part}"
  logInfo "Checked the reader failure, stack destruction, two returns and Sail retirement."
