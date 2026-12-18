import SailVerifyKeyHashResultCall
import Lean

/-!
  # The paired five-call verification audit

  Checked claims:
  * The measured secp256k1 inputs and replies reach the returned bit.
  * All service choices lead through both returns to the helper byte.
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
      (``CoreKeyHash.codeGap, [``Permissions.protectedCode]),
      (``CoreKeyHash.parserImages, [``CoreKeyHash.codeKept, ``CoreKeyHash.codeGap,
        ``KeyHash.ParserReply.frame]),
      (``CoreKeyHash.verifyImages, [``CoreKeyHash.codeKept, ``CoreKeyHash.codeGap,
        ``KeyHash.VerifyABI.frame]),
      (``CoreKeyHash.scalarCopy, [``KeyHash.ScalarMoved.path, ``KeyHash.ScalarMoved.safe,
        ``KeyHash.ScalarArgs.reply, ``CoreKeyHash.serviceCopy]),
      (``CoreKeyHash.scalars, [``CoreKeyHash.scalarCopy, ``CoreKeyHash.SigPath.paired,
        ``KeyHash.AtPair.path]),
      (``CoreKeyHash.publicKey, [``CoreSequence.paired, ``KeyHash.AtPubParse.dispatch,
        ``KeyHash.AtPubParse.path]),
      (``CoreKeyHash.initializePair, [``CoreKeyHash.parserImages, ``CoreSequence.paired,
        ``KeyHash.AtDer.path, ``KeyHash.AtCompact.path, ``KeyHash.CompactReply.answer]),
      (``CoreKeyHash.ParsedPair, [``CoreSequence.PairedPath, ``KeyHash.PublicReply,
        ``KeyHash.AtDer, ``KeyHash.CompactReply, ``KeyHash.PairReply, ``KeyHash.ParsedDer,
        ``CoreKeyHash.SigReturn]),
      (``CoreKeyHash.parsePair, [``CoreKeyHash.publicKey, ``CoreKeyHash.initializePair,
        ``CoreKeyHash.scalars, ``CoreKeyHash.parserImages, ``CoreKeyHash.ending,
        ``KeyHash.ParsedDer.path]),
      (``CoreKeyHash.normalize, [``CoreKeyHash.parserImages, ``CoreSequence.paired,
        ``KeyHash.SecpCall.path]),
      (``CoreKeyHash.verify, [``CoreKeyHash.verifyImages, ``CoreSequence.paired,
        ``KeyHash.SecpCall.path, ``CoreKeyHash.ending, ``KeyHash.VerifierResult.path]),
      (``CoreKeyHash.Verified, [``CoreKeyHash.ParsedPair, ``KeyHash.NormalizeReply,
        ``KeyHash.VerifyReply, ``KeyHash.VerifierResult, ``CoreKeyHash.SigReturn]),
      (``CoreKeyHash.verified, [``CoreKeyHash.parsePair, ``CoreKeyHash.ParsedPair.images,
        ``CoreKeyHash.normalize, ``CoreKeyHash.verify]),
      (``CoreKeyHash.publish, [``CoreKeyHash.ending, ``CoreKeyHash.SigPath.across,
        ``KeyHash.HelperReturned.path, ``KeyHash.CheckerRelease]),
      (``CoreKeyHash.Published, [``KeyHash.CheckerRelease, ``KeyHash.HelperReturned,
        ``KeyHash.AtResult, ``CoreKeyHash.SigReturn]),
      (``CoreKeyHash.ThroughResult, [``CoreKeyHash.ThroughHandler, ``Core.Legacy.caller,
        ``CoreKeyHash.SingleCall, ``KeyHash.VerifiedPair, ``KeyHash.VerifiedRun,
        ``CoreKeyHash.Verified, ``CoreKeyHash.Published]),
      (``CoreKeyHash.throughResult, [``CoreKeyHash.liftHandler, ``CoreKeyHash.pairedSingle,
        ``CoreKeyHash.SingleCall.images, ``CoreKeyHash.verified, ``CoreKeyHash.publish]),
      (``CoreKeyHash.ResultTrace, [``CoreKeyHash.Observed, ``CoreKeyHash.AtHandler,
        ``CoreKeyHash.SingleCall, ``CoreKeyHash.Verified, ``CoreKeyHash.Published,
        ``Core.Legacy.caller]),
      (``CoreKeyHash.ThroughResult.witness, [``CoreKeyHash.ThroughHandler.witness,
        ``KeyHash.VerifiedPair.witness, ``KeyHash.VerifierResult.result,
        ``KeyHash.AtResult.success, ``KeyHash.AtResult.byte]),
      (``CoreKeyHash.resultCall, [``KeyHash.reachVerifiedPair_of_weight,
        ``CoreKeyHash.throughResult, ``KeyHash.VerifiedSingle.toPublic, ``KeyHash.PairExit])] do
    let direct := (env.find? root).get!.getUsedConstantsAsSet
    for part in required do
      unless direct.contains part do throwError "{root} missing direct edge to {part}"
  let root := ``CoreKeyHash.resultCall
  let used := ((visit env root).run {}).2
  for part in [``CoreKeyHash.liftOperands, ``CoreKeyHash.positive,
      ``CoreKeyHash.signatureCall, ``CoreKeyHash.builder, ``CoreKeyHash.deleted,
      ``CoreKeyHash.checkerCall, ``CoreKeyHash.constant, ``CoreKeyHash.scalarCopy,
      ``CoreKeyHash.publicKey, ``CoreKeyHash.initializePair, ``CoreKeyHash.normalize,
      ``CoreKeyHash.verify, ``CoreKeyHash.publish, ``CoreKeyHash.codeGap,
      ``CoreKeyHash.ending, ``CoreSequence.paired, ``paired_segment_closed, ``sailStep_agrees,
      ``VerifySequencePool.respond, ``KeyHash.reachSingle_of_weight,
      ``KeyHash.reachParsedPair_of_weight, ``KeyHash.ParsedSingle.verified,
      ``KeyHash.VerifiedSingle.finish, ``KeyHash.VerifyRequest.finish,
      ``KeyHash.PairChecked.verified, ``KeyHash.AtResult.publicExit] do
    unless used.contains part do throwError "{root} omits {part}"
  logInfo m!"{root} pairs the actual calls through the interpreter verdict."
  let root := ``CoreKeyHash.ThroughResult.witness
  let used := ((visit env root).run {}).2
  for part in [``KeyHash.PairChecked.witness, ``KeyHash.VerifiedPair.witness,
      ``CoreKeyHash.ThroughHandler.witness, ``CoreKeyHash.ThroughOperands.witness] do
    unless used.contains part do throwError "{root} omits {part}"
  logInfo m!"{root} instantiates the service replies on the same caller."
