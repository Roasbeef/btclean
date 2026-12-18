import SailVerifyKeyHashParserVerified
import Lean

/-!
  # Pairing the variable-width DER verification path

  Checked claims:
  * The two scalar moves use the reached memory and exact widths.
  * Normal, excess-width and numeric overflow paths all reach
    the paired verifier return under the same admitted replies.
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
      (``CoreKeyHash.Parser.Moved, [``KeyHash.Strict.Transfer, ``CoreSequence.PairedPath,
        ``KeyHash.Short.Args, ``VerifySequencePool.move, ``VerifySequencePool.respond]),
      (``CoreKeyHash.Parser.moved, [``KeyHash.Strict.Transfer, ``CoreSequence.paired,
        ``CoreKeyHash.codeKept, ``CoreKeyHash.codeGap, ``KeyHash.Short.Moved.path,
        ``KeyHash.Short.Moved.copied]),
      (``CoreKeyHash.Parser.Route, [``Parser.Moved, ``CoreSequence.PairedPath]),
      (``CoreKeyHash.Parser.route, [``Parser.moved, ``CoreSequence.paired,
        ``KeyHash.Strict.Route]),
      (``CoreKeyHash.Parser.Slots, [``KeyHash.Lax.Upper, ``KeyHash.Lax.Staged,
        ``KeyHash.Lax.Source, ``Parser.Route]),
      (``CoreKeyHash.Parser.slots, [``Parser.route, ``KeyHash.Lax.Upper.path,
        ``KeyHash.Lax.Staged.path, ``KeyHash.Lax.Staged.ready]),
      (``CoreKeyHash.Parser.Compact, [``KeyHash.Strict.Request, ``CoreSequence.PairedPath,
        ``KeyHash.PairReply]),
      (``CoreKeyHash.Parser.compact, [``CoreSequence.paired, ``CoreKeyHash.parserImages,
        ``KeyHash.Strict.Request.path, ``KeyHash.Strict.Request.request]),
      (``CoreKeyHash.Parser.resetPath, [``Parser.compact, ``KeyHash.Strict.ResetPath]),
      (``CoreKeyHash.Parser.calls, [``Parser.compact, ``Parser.resetPath,
        ``KeyHash.Strict.Path]),
      (``CoreKeyHash.Parser.Parsed, [``Parser.Slots, ``Parser.Calls, ``KeyHash.ParsedDer,
        ``CoreKeyHash.SigReturn, ``KeyHash.PairReply, ``Core.SecpParse.keptDigits]),
      (``CoreKeyHash.Parser.parse, [``CoreKeyHash.publicKey, ``CoreKeyHash.initializePair,
        ``Parser.slots, ``Parser.calls, ``CoreKeyHash.ending, ``KeyHash.Lax.Run]),
      (``CoreKeyHash.Parser.Verified, [``Parser.Parsed, ``KeyHash.NormalizeReply,
        ``KeyHash.VerifyReply, ``KeyHash.VerifierResult, ``CoreKeyHash.SigReturn]),
      (``CoreKeyHash.Parser.verified, [``Parser.parse, ``CoreKeyHash.normalize,
        ``CoreKeyHash.verify, ``KeyHash.Lax.Returned])] do
    let direct := (env.find? root).get!.getUsedConstantsAsSet
    for part in required do
      unless direct.contains part do throwError "{root} missing direct edge to {part}"
  let root := ``CoreKeyHash.Parser.verified
  let used := ((visit env root).run {}).2
  for part in [``Parser.moved, ``Parser.route, ``Parser.compact, ``Parser.slots,
      ``Parser.calls, ``CoreKeyHash.parserImages, ``CoreKeyHash.verifyImages,
      ``CoreKeyHash.ending, ``paired_segment_closed, ``paired_end_closed,
      ``KeyHash.Strict.Transfer, ``KeyHash.Strict.Path, ``KeyHash.Lax.Staged,
      ``KeyHash.Lax.Upper, ``CoreKeyHash.publicKey, ``CoreKeyHash.initializePair] do
    unless used.contains part do throwError "{root} omits {part}"
  logInfo m!"{root} pairs the actual lax parser and verification run."
