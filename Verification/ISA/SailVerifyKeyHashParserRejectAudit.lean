import SailVerifyKeyHashParserExecution
import Lean

/-!
  # Paired returns on every checked signing method and parser branch

  Checked claims:
  * Either parse failure reaches the paired false return.
  * Lax success and failure reach the selected measured digest
    and public output under the original admitted responses.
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
      (``CoreKeyHash.Parser.Failed, [``KeyHash.AtPubParse, ``KeyHash.PublicReply,
        ``KeyHash.AtDer, ``KeyHash.AtCompact, ``KeyHash.CompactReply, ``KeyHash.PubFailed,
        ``CoreKeyHash.SigReturn]),
      (``CoreKeyHash.Parser.failure, [``CoreKeyHash.publicKey, ``CoreKeyHash.parserImages,
        ``CoreKeyHash.initializePair, ``CoreKeyHash.ending, ``KeyHash.ParseRejection]),
      (``CoreKeyHash.Parser.Rejected, [``Parser.Through, ``KeyHash.RejectsParse,
        ``KeyHash.ParseRejection, ``Parser.Failed, ``Parser.Exit]),
      (``CoreKeyHash.Parser.rejectCall, [``Parser.branches, ``Spend.scriptCheck_failedParse,
        ``KeyHash.Lax.rejectParse, ``Parser.failure, ``KeyHash.PubFailed.result]),
      (``CoreKeyHash.Parser.RejectedRun, [``Parser.Arrival, ``Parser.Failed, ``Parser.Exit]),
      (``CoreKeyHash.Parser.Rejected.witness, [``Parser.Through.witness,
        ``KeyHash.RejectsParse.witness, ``Parser.Arrival.read, ``Parser.RejectedRun]),
      (``CoreKeyHash.Parser.Outcome, [``Spend.keyParses, ``BtcLean.Secp256k1.Der.parseLax,
        ``Parser.Public, ``Parser.Rejected]),
      (``CoreKeyHash.Parser.outcome, [``Parser.publicCall, ``Parser.rejectCall,
        ``Parser.Outcome]),
      (``CoreKeyHash.Parser.Execution, [``Spend.keyParses, ``BtcLean.Secp256k1.Der.parseLax,
        ``Parser.PublicRun, ``Parser.RejectedRun]),
      (``CoreKeyHash.Parser.Outcome.witness, [``Parser.Public.witness,
        ``Parser.Rejected.witness, ``Parser.Execution])] do
    let direct := (env.find? root).get!.getUsedConstantsAsSet
    for part in required do
      unless direct.contains part do throwError "{root} missing direct edge to {part}"
  let root := ``CoreKeyHash.Parser.outcome
  let used := ((visit env root).run {}).2
  for part in [``Parser.verified, ``Parser.calls, ``Parser.slots, ``Parser.moved,
      ``CoreKeyHash.publicKey, ``CoreKeyHash.initializePair, ``CoreKeyHash.publish,
      ``CoreKeyHash.pairedExit, ``Writer.digest, ``Writer.inputRow, ``Writer.outputRow,
      ``Writer.Service.images, ``Writer.Origin.finish, ``CoreKeyHash.pairedSingle,
      ``CoreKeyHash.hashSite, ``KeyHash.reachSelected_of_weight, ``KeyHash.Lax.parse,
      ``KeyHash.Lax.Checked.verified, ``Core.SecpParse.Faithful.composedLax,
      ``KeyHash.Lax.rejectParse, ``KeyHash.Lax.rejected, ``Parser.failure,
      ``paired_segment_closed, ``paired_end_closed] do
    unless used.contains part do throwError "{root} omits {part}"
  logInfo m!"{root} pairs the two hash routes, failed key and DER exits and verification."
  let root := ``CoreKeyHash.Parser.Outcome.witness
  let used := ((visit env root).run {}).2
  for part in [``Writer.ThroughHash.witness, ``CoreKeyHash.ThroughOperands.witness,
      ``KeyHash.Lax.Checked.witness, ``KeyHash.Strict.Through.witness,
      ``LegacyWriter.finalReply_exists, ``Parser.Through.witness, ``Parser.Arrival.read,
      ``Parser.Exit, ``KeyHash.RejectsParse.witness] do
    unless used.contains part do throwError "{root} omits {part}"
  logInfo m!"{root} reaches the measured digest and the indicated public result."
