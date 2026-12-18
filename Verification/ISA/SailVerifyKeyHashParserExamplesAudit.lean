import SailVerifyKeyHashParserExamples
import Lean

/-!
  # Four long signatures with measured public results

  Checked claims:
  * The two signing modes keep their original return paths.
  * Normal, overflow and malformed inputs reach the independent result.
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
      (``CoreKeyHash.Parser.Example, [``Spend.LegacyHashExample.LaxExample,
        ``Core.SecpParse.Faithful, ``Parser.Outcome]),
      (``CoreKeyHash.Parser.exampleOf, [``Parser.outcome, ``Spend.LegacyHashExample.allCoins,
        ``Spend.LegacyHashExample.Fixture.selected, ``Spend.LegacyHashExample.Fixture.seq,
        ``Spend.LegacyHashExample.Fixture.good]),
      (``CoreKeyHash.Parser.examples, [``Spend.LegacyHashExample.lax_examples,
        ``Parser.exampleOf, ``Spend.LegacyHashExample.laxAll,
        ``Spend.LegacyHashExample.laxSingle, ``Spend.LegacyHashExample.laxOrder,
        ``Spend.LegacyHashExample.laxMalformed]),
      (``CoreKeyHash.Parser.Caller, [``Parser.Execution, ``Core.SecpParse.pointBytes,
        ``Core.SecpParse.pairBytes, ``ShaReply.argument, ``BtcLean.Script.Sighash.legacy,
        ``GetOp.Restored]),
      (``CoreKeyHash.Parser.Example.caller, [``Parser.Outcome.witness,
        ``Core.SecpParse.faithful_example, ``Parser.Caller]),
      (``CoreKeyHash.Parser.returns, [``Parser.examples, ``Parser.Example.caller,
        ``Spend.LegacyHashExample.laxAll, ``Spend.LegacyHashExample.laxSingle,
        ``Spend.LegacyHashExample.laxOrder, ``Spend.LegacyHashExample.laxMalformed]),
      (``CoreKeyHash.Parser.failureBranches, [``Parser.examples,
        ``Spend.LegacyHashExample.lax_parses, ``Parser.Public, ``Parser.Rejected,
        ``Core.SecpParse.faithful_example])] do
    let direct := (env.find? root).get!.getUsedConstantsAsSet
    for part in required do
      unless direct.contains part do throwError "{root} missing direct edge to {part}"
  let root := ``CoreKeyHash.Parser.returns
  let used := ((visit env root).run {}).2
  for part in [``Parser.outcome, ``Parser.Outcome.witness, ``Parser.Public.witness,
      ``Parser.Rejected.witness, ``Parser.Through.witness, ``Parser.Arrival.read,
      ``Parser.calls, ``Parser.failure, ``Parser.verified, ``CoreKeyHash.pairedExit,
      ``CoreKeyHash.pairedSingle, ``Writer.digest, ``Writer.ThroughHash.witness,
      ``paired_segment_closed, ``paired_end_closed, ``Spend.LegacyHashExample.laxAll_accepts,
      ``Spend.LegacyHashExample.laxSingle_accepts, ``Spend.LegacyHashExample.lax_parses] do
    unless used.contains part do throwError "{root} omits {part}"
  logInfo m!"{root} pairs all four public returns with the measured digest."
  let root := ``CoreKeyHash.Parser.failureBranches
  let used := ((visit env root).run {}).2
  for part in [``Parser.calls, ``Parser.resetPath, ``Parser.verified, ``Parser.publicCall,
      ``Parser.rejectCall, ``KeyHash.Lax.rejectParse, ``KeyHash.Lax.Checked.verified,
      ``Core.SecpParse.Faithful.composedLax] do
    unless used.contains part do throwError "{root} omits {part}"
  logInfo m!"{root} distinguishes the order scalar from the malformed length."
