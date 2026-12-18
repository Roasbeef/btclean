import SailVerifyKeyHashPublicExample
import Lean

/-!
  # The paired RV64 public script return audit

  Checked claims:
  * Both Boolean branches use the measured vector and caller.
  * Every reply reaches a status and the actual signed examples
    use the supplied faithful representations.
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
      (``CoreKeyHash.releaseBoth, [``KeyHash.OperandsReleased.path, ``CoreKeyHash.deleteAt]),
      (``CoreKeyHash.trueDepth, [``KeyHash.TrueDepth.path, ``CoreKeyHash.releaseBoth,
        ``CoreSequence.checked]),
      (``CoreKeyHash.normal, [``CoreKeyHash.deleteAt, ``CoreSequence.finish,
        ``CoreSequence.paired]),
      (``CoreKeyHash.returnedBoolean, [``CoreKeyHash.releaseBoth, ``CoreKeyHash.trueDepth,
        ``CoreKeyHash.normal]),
      (``CoreKeyHash.PublicExit, [``KeyHash.TrueOutput, ``KeyHash.FalseOutput,
        ``CoreSequence.PairedRun, ``Verify.ThroughStack, ``Verify.Routed, ``GetOp.Restored,
        ``Tokenizer.Keeps]),
      (``CoreKeyHash.pairedExit, [``CoreKeyHash.returnedBoolean, ``CoreSequence.cleanup,
        ``KeyHash.PairExit, ``CoreKeyHash.PublicExit]),
      (``CoreKeyHash.Public, [``Core.Legacy.caller, ``CoreKeyHash.ThroughResult,
        ``CoreKeyHash.PublicExit]),
      (``CoreKeyHash.liftPublic, [``CoreKeyHash.ThroughHandler.extend,
        ``CoreKeyHash.pairedExit]),
      (``CoreKeyHash.publicCall, [``CoreKeyHash.resultCall, ``CoreKeyHash.liftPublic,
        ``Core.SecpParse.Faithful, ``Core.SecpParse.Pair32, ``BtcLean.Script.scriptCheck]),
      (``CoreKeyHash.PublicRun, [``CoreKeyHash.ResultTrace, ``CoreKeyHash.PublicExit,
        ``Core.Legacy.caller]),
      (``CoreKeyHash.Public.witness, [``CoreKeyHash.ThroughResult.witness,
        ``CoreKeyHash.PublicRun, ``GetOp.Restored]),
      (``CoreKeyHash.PublicCase, [``CoreKeyHash.Public, ``Core.SecpParse.Faithful,
        ``Core.SecpParse.Pair32, ``BtcLean.Script.scriptCheck]),
      (``CoreKeyHash.publicCase, [``CoreKeyHash.publicCall]),
      (``CoreKeyHash.publicCases, [``CoreKeyHash.publicCase,
        ``Spend.LegacyHashExample.signedSingle_fields32,
        ``Spend.LegacyHashExample.invalidSingle_fields32,
        ``Spend.LegacyHashExample.signedSingle_accepts,
        ``Spend.LegacyHashExample.invalidSingle_rejects]),
      (``CoreKeyHash.CallerResult, [``CoreKeyHash.PublicRun, ``Core.SecpParse.pointBytes,
        ``Core.SecpParse.pairBytes, ``GetOp.Restored]),
      (``CoreKeyHash.PublicCase.caller, [``Core.SecpParse.faithful_example,
        ``CoreKeyHash.Public.witness]),
      (``CoreKeyHash.publicReturns, [``CoreKeyHash.publicCases,
        ``CoreKeyHash.PublicCase.caller, ``CoreKeyHash.CallerResult])] do
    let direct := (env.find? root).get!.getUsedConstantsAsSet
    for part in required do
      unless direct.contains part do throwError "{root} missing direct edge to {part}"
  let root := ``CoreKeyHash.publicCall
  let used := ((visit env root).run {}).2
  for part in [``CoreKeyHash.positive, ``CoreKeyHash.signatureCall, ``CoreKeyHash.builder,
      ``CoreKeyHash.deleted, ``CoreKeyHash.checkerCall, ``CoreKeyHash.transferKey,
      ``CoreKeyHash.transferSignature, ``CoreKeyHash.constant, ``CoreKeyHash.parsePair,
      ``CoreKeyHash.scalarCopy, ``CoreKeyHash.normalize, ``CoreKeyHash.verify,
      ``CoreKeyHash.publish, ``CoreKeyHash.trueDepth, ``CoreKeyHash.releaseBoth,
      ``CoreKeyHash.deleteAt, ``CoreKeyHash.normal, ``CoreSequence.cleanup,
      ``CoreSequence.finish, ``CoreSequence.paired, ``paired_segment_closed,
      ``sailStep_agrees, ``VerifySequencePool.respond, ``KeyHash.VerifiedSingle.toPublic,
      ``KeyHash.AtResult.publicExit, ``KeyHash.AtResult.reject, ``KeyHash.AtResult.accept,
      ``KeyHash.AtResult.trueDepth, ``KeyHash.reachVerifiedPair_of_weight,
      ``KeyHash.VerifyRequest.finish] do
    unless used.contains part do throwError "{root} omits {part}"
  logInfo m!"{root} pairs both branches to the supplied caller."
  let root := ``CoreKeyHash.publicReturns
  let used := ((visit env root).run {}).2
  for part in [``CoreKeyHash.publicCall, ``CoreKeyHash.pairedExit,
      ``CoreKeyHash.ThroughResult.witness, ``CoreKeyHash.ThroughHandler.witness,
      ``CoreKeyHash.ResultTrace, ``CoreKeyHash.PublicRun, ``Core.SecpParse.faithful_example,
      ``KeyHash.VerifiedPair.witness, ``KeyHash.PairChecked.witness,
      ``Spend.LegacyHashExample.signedSingle_accepts,
      ``Spend.LegacyHashExample.invalidSingle_rejects, ``CoreSequence.finish,
      ``paired_segment_closed, ``sailStep_agrees] do
    unless used.contains part do throwError "{root} omits {part}"
  logInfo m!"{root} reaches both public results on checked client paths."
