import SailVerifySequenceJoint
import Lean

/-!
  # Dependencies of the RV64 Core and joint Sail results

  Inspect the pairing argument separately from the supplied checked run.
  Then require both depth branches, the concrete entries and the
  independent verdict in the result for a transaction in a block.

  Checked claims:
  * The lift uses the loop, concrete service edges and both Sail returns.
  * The final result uses both paired clients and all four checked runs.
-/

open Lean BtcLean.Impl.ISA BtcLean.Impl.ISA.RV64 BtcLean.Impl.ISA.RV64.SailCheck

private partial def visit (env : Environment) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  if let some c := env.find? n then
    for child in c.getUsedConstantsAsSet do visit env child

set_option maxRecDepth 65536 in
run_cmd do
  let env ← getEnv
  let pairing := [``CoreSequence.initial, ``CoreSequence.fetches, ``halfword_join,
    ``CoreSequence.gap, ``CoreSequence.External.keeps, ``VerifySequencePool.ordinary,
    ``CoreSequence.fills, ``CoreSequence.allocate, ``CoreSequence.insertion,
    ``CoreSequence.transfer, ``CoreSequence.spareCopy, ``CoreSequence.release,
    ``CoreSequence.reached, ``CoreSequence.interpreter, ``CoreSequence.cleanup,
    ``CoreSequence.finish, ``ClosedImages, ``paired_segment_closed, ``paired_end_closed,
        ``sailStep_agrees]
  let caller := [``CoreSequence.liftRun, ``Spend.SequenceFixture.agree_four_of_weight,
    ``Spend.SequenceFixture.agree_four, ``Spend.SequenceFixture.count_of_weight,
    ``VerifySequenceFixture.entry, ``VerifySequenceFixture.entryLimit,
    ``VerifySequencePool.runtime, ``VerifySequencePool.excess,
    ``Verify.returns_sequence, ``Verify.returns_sequenceOverLimit,
    ``Eval.Payload.returns_sequence, ``Eval.Payload.returns_excess, ``Eval.Payload.Sequence.loop,
    ``Eval.Payload.Excess.reportDepth, ``Verify.finishStack,
    ``Spend.scriptCheck_pushSequence, ``Spend.scriptCheck_pushSequenceOverLimit]
  let joint := [``CoreSequence.agree_of_weight, ``SequenceFixture.agree_of_weight,
    ``paired_executeSpend, ``paired_executePushOverLimit,
    ``X86.Verify.returns_sequence, ``X86.Verify.returns_sequenceOverLimit,
    ``X86.Verify.SequencePool.entry, ``X86.Verify.SequencePool.entryLimit]
  for (root, required) in [(``CoreSequence.liftRun, pairing),
      (``CoreSequence.agree_of_weight, caller), (``agree_joint_of_weight, joint)] do
    let used := ((visit env root).run {}).2
    for part in required do
      unless used.contains part do throwError "{root} omits {part}"
    logInfo m!"{root} uses all {required.length} required dependencies."
