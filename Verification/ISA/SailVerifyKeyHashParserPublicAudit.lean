import SailVerifyKeyHashParserPublicWitness
import Lean

/-!
  # Pairing every parsed input through the public caller

  Checked claims:
  * Each original hash method and every admitted verifier reply reach
    the paired public exit. The witnessed digest uses the measured x10.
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
      (``CoreKeyHash.Parser.Exit, [``CoreKeyHash.Published, ``CoreKeyHash.PublicExit]),
      (``CoreKeyHash.Parser.Ready, [``KeyHash.CheckerResumed, ``ShaReply.argument,
        ``KeyHash.returnedTest, ``KeyHash.PubWrites, ``Parser.Exit]),
      (``CoreKeyHash.Parser.regularReady, [``Writer.Origin.finish,
        ``LegacyWriter.MessagePost.resume, ``LegacyWriter.Modes.HashCaller.path]),
      (``CoreKeyHash.Parser.singleReady, [``CoreKeyHash.SingleCall,
        ``KeyHash.AtPubParse.result, ``KeyHash.AtResult.publicExit, ``CoreKeyHash.publish,
        ``CoreKeyHash.pairedExit]),
      (``CoreKeyHash.Parser.preparedSingle, [``KeyHash.OperandsThrough.extend,
        ``KeyHash.FromHandler.booleanSpace, ``Spend.PushSequence.bounds]),
      (``CoreKeyHash.Parser.Through, [``BtcLean.Script.Sighash.isSingle,
        ``CoreKeyHash.ThroughHandler, ``CoreKeyHash.SingleCall, ``Writer.ThroughHash]),
      (``CoreKeyHash.Parser.branches, [``Writer.resume, ``Parser.regularReady,
        ``KeyHash.reachSingle_of_weight, ``CoreKeyHash.liftHandler, ``Parser.preparedSingle,
        ``CoreKeyHash.pairedSingle, ``Parser.singleReady]),
      (``CoreKeyHash.Parser.Arrival, [``CoreKeyHash.Observed, ``CoreKeyHash.AtHandler,
        ``CoreKeyHash.SingleCall, ``Writer.Arrival]),
      (``CoreKeyHash.Parser.Through.witness, [``CoreKeyHash.ThroughHandler.witness,
        ``Writer.ThroughHash.arrival, ``Parser.Arrival]),
      (``CoreKeyHash.Parser.Arrival.read, [``Parser.Arrival, ``ShaReply.argument,
        ``BtcLean.Script.Sighash.legacy, ``KeyHash.returnedTest]),
      (``CoreKeyHash.Parser.Accepted, [``KeyHash.Lax.Verified, ``KeyHash.Lax.Returned,
        ``Parser.Verified, ``Parser.Exit]),
      (``CoreKeyHash.Parser.accept, [``KeyHash.Lax.verify, ``Parser.verified,
        ``KeyHash.VerifierResult.restored, ``KeyHash.VerifierResult.result]),
      (``CoreKeyHash.Parser.Public, [``Parser.Through, ``Parser.Accepted,
        ``Core.SecpParse.LaxFields]),
      (``CoreKeyHash.Parser.publicCall, [``Parser.branches,
        ``Core.SecpParse.laxFields_of_parse, ``Parser.accept]),
      (``CoreKeyHash.Parser.PublicRun, [``Parser.Arrival, ``Parser.Verified, ``Parser.Exit]),
      (``CoreKeyHash.Parser.Public.witness, [``Parser.Through.witness,
        ``KeyHash.Lax.Verified.witness, ``Parser.Arrival.read, ``Parser.PublicRun])] do
    let direct := (env.find? root).get!.getUsedConstantsAsSet
    for part in required do
      unless direct.contains part do throwError "{root} missing direct edge to {part}"
  let root := ``CoreKeyHash.Parser.publicCall
  let used := ((visit env root).run {}).2
  for part in [``Parser.verified, ``Parser.calls, ``Parser.slots, ``Parser.moved,
      ``CoreKeyHash.publicKey, ``CoreKeyHash.initializePair, ``CoreKeyHash.publish,
      ``CoreKeyHash.pairedExit, ``Writer.digest, ``Writer.inputRow, ``Writer.outputRow,
      ``Writer.Service.images, ``Writer.Origin.finish, ``CoreKeyHash.pairedSingle,
      ``CoreKeyHash.hashSite, ``KeyHash.reachSelected_of_weight, ``KeyHash.Lax.parse,
      ``KeyHash.Lax.Checked.verified, ``Core.SecpParse.Faithful.composedLax,
      ``paired_segment_closed, ``paired_end_closed] do
    unless used.contains part do throwError "{root} omits {part}"
  logInfo m!"{root} pairs the regular and missing-output paths for any lax fields."
  let root := ``CoreKeyHash.Parser.Public.witness
  let used := ((visit env root).run {}).2
  for part in [``Writer.ThroughHash.witness, ``CoreKeyHash.ThroughOperands.witness,
      ``KeyHash.Lax.Checked.witness, ``KeyHash.Strict.Through.witness,
      ``LegacyWriter.finalReply_exists, ``Parser.Through.witness, ``Parser.Arrival.read,
      ``Parser.Exit] do
    unless used.contains part do throwError "{root} omits {part}"
  logInfo m!"{root} witnesses the caller through the measured digest and public status."
