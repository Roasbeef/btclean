import SailVerifyKeyHashWriterExamples
import Lean

/-!
  # Pairing the regular caller through the public result

  Checked claims:
  * All admitted calls retain the same checker through the public status.
  * Both ALL fixtures read back the completed digest and ABI result.
-/

open Lean BtcLean.Impl.ISA BtcLean.Impl.ISA.RV64 BtcLean.Impl.ISA.RV64.SailCheck
open BtcLean.Impl.ISA.RV64.VerifySplitFixture

open BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
open BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash

private partial def visit (env : Environment) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  if let some c := env.find? n then
    for child in c.getUsedConstantsAsSet do visit env child

set_option maxRecDepth 65536 in
run_cmd do
  let env ← getEnv
  for (root, required) in [
      (``CoreKeyHash.Writer.Origin.finish, [``LegacyWriter.Modes.HashCaller.path,
        ``LegacyWriter.MessagePost.resume, ``LegacyWriter.finishChecker,
        ``KeyHash.AtResult.publicExit, ``CoreKeyHash.publish, ``CoreKeyHash.pairedExit]),
      (``CoreKeyHash.Writer.resume, [``Writer.enterHash,
        ``LegacyWriter.Modes.reachLegacy_of_weight, ``LegacyWriter.Modes.HashThrough.extend]),
      (``CoreKeyHash.Writer.Public, [``Writer.ThroughHash, ``KeyHash.VerifiedPair,
        ``KeyHash.VerifiedRun, ``CoreKeyHash.Verified, ``CoreKeyHash.Published,
        ``CoreKeyHash.PublicExit]),
      (``CoreKeyHash.Writer.publicCall, [``Writer.resume, ``LegacyWriter.MessagePost.resume,
        ``KeyHash.CheckerResumed.parsePair, ``KeyHash.PairChecked.verified,
        ``CoreKeyHash.verified, ``Writer.Origin.finish]),
      (``CoreKeyHash.Writer.Arrival, [``CoreKeyHash.Observed, ``CoreKeyHash.AtHandler,
        ``Writer.Origin, ``Writer.Returned, ``Writer.Result, ``LegacyWriter.Modes.Sending]),
      (``CoreKeyHash.Writer.ThroughHash.arrival, [``Writer.ThroughHash.witness,
        ``Writer.Arrival]),
      (``CoreKeyHash.Writer.PublicRun, [``Writer.Arrival, ``CoreKeyHash.Verified,
        ``CoreKeyHash.Published, ``CoreKeyHash.PublicExit]),
      (``CoreKeyHash.Writer.Public.witness, [``Writer.ThroughHash.arrival,
        ``KeyHash.VerifiedPair.witness, ``KeyHash.VerifierResult.result,
        ``KeyHash.AtResult.success, ``KeyHash.AtResult.byte]),
      (``CoreKeyHash.Writer.AllCase, [``Writer.Public, ``Spend.LegacyHashExample.allPreimage,
        ``Spend.LegacyHashExample.allDigest, ``Core.SecpParse.Pair32,
        ``Core.SecpParse.Faithful]),
      (``CoreKeyHash.Writer.allCase, [``Writer.publicCall,
        ``Spend.LegacyHashExample.AllFields, ``Spend.keyHashCode]),
      (``CoreKeyHash.Writer.allCases, [``Writer.allCase,
        ``Spend.LegacyHashExample.signedAll_fields,
        ``Spend.LegacyHashExample.invalidAll_fields,
        ``Spend.LegacyHashExample.signedAll_accepts,
        ``Spend.LegacyHashExample.invalidAll_rejects]),
      (``CoreKeyHash.Writer.AllResult, [``Writer.PublicRun, ``ShaReply.argument,
        ``LegacyWriter.Modes.Sending, ``Spend.LegacyHashExample.allPreimage,
        ``Spend.LegacyHashExample.allDigest, ``GetOp.Restored]),
      (``CoreKeyHash.Writer.AllCase.caller, [``Writer.Public.witness,
        ``Core.SecpParse.faithful_example]),
      (``CoreKeyHash.Writer.allReturns, [``Writer.AllCase.caller, ``Writer.allCases,
        ``Spend.LegacyHashExample.all_preimages, ``Spend.LegacyHashExample.all_digest])] do
    let direct := (env.find? root).get!.getUsedConstantsAsSet
    for part in required do
      unless direct.contains part do throwError "{root} missing direct edge to {part}"
  let root := ``CoreKeyHash.Writer.allCases
  let used := ((visit env root).run {}).2
  for part in [``Writer.publicCall, ``Writer.digest, ``Writer.reads, ``Writer.inputRow,
      ``Writer.outputRow, ``Writer.Path.paired, ``Writer.Service.images,
      ``paired_segment_closed, ``paired_end_closed, ``LegacyWriter.Modes.Sending.doubleHash,
      ``LegacyWriter.DigestFrame.finishAt, ``LegacyWriter.OutputLive.doubleHashAt,
      ``LegacyWriter.MessagePost.resume, ``BtcLean.Script.Sighash.legacy_eq_digest,
      ``KeyHash.reachSelected_of_weight, ``CoreKeyHash.publicKey, ``CoreKeyHash.parsePair,
      ``CoreKeyHash.normalize, ``CoreKeyHash.verify, ``CoreKeyHash.publish,
      ``CoreKeyHash.pairedExit] do
    unless used.contains part do throwError "{root} omits {part}"
  logInfo m!"{root} pairs every admitted regular call through both public exits."
  let root := ``CoreKeyHash.Writer.allReturns
  let used := ((visit env root).run {}).2
  for part in [``Writer.ThroughHash.witness, ``CoreKeyHash.ThroughOperands.witness,
      ``LegacyWriter.reply_exists, ``LegacyWriter.finalReply_exists,
      ``KeyHash.VerifiedPair.witness, ``Core.SecpParse.faithful_example,
      ``Writer.Origin.finish, ``Writer.Public.witness,
      ``Spend.LegacyHashExample.signedAll_accepts,
      ``Spend.LegacyHashExample.invalidAll_rejects] do
    unless used.contains part do throwError "{root} omits {part}"
  logInfo m!"{root} witnesses both signing preimages, actual x10 digest slices and status words."
