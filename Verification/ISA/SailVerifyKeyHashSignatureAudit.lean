import SailVerifyKeyHashSignatureExample
import Lean

/-!
  # Dependencies of the paired RV64 CHECKSIG entry

  Checked claims:
  * The hash replies and comparison feed the actual handler,
    operand loads and checked call.
  * Both selected fixtures use the original caller and the same
    four hash-service choices through the last dispatch.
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
      (``CoreKeyHash.positive, [``CoreKeyHash.decision, ``CoreKeyHash.deleteAt,
        ``CoreSequence.paired, ``CoreSequence.checked]),
      (``CoreKeyHash.AtHandler, [``KeyHash.Decided, ``KeyHash.EqualSuccess, ``KeyHash.Entered,
        ``CoreSequence.PairedPath, ``Loaded]),
      (``CoreKeyHash.liftHandler, [``CoreKeyHash.liftOperands,
        ``CoreKeyHash.ThroughOperands.extend, ``CoreKeyHash.positive]),
      (``CoreKeyHash.ThroughHandler.witness, [``CoreKeyHash.ThroughOperands.witness,
        ``CoreKeyHash.Observed, ``CoreKeyHash.AtHandler]),
      (``CoreKeyHash.SignatureCall, [``KeyHash.AtSigCall, ``KeyHash.SigOperands,
        ``KeyHash.SigContext, ``CoreSequence.PairedPath, ``Loaded]),
      (``CoreKeyHash.signatureCall, [``CoreSequence.paired, ``CoreSequence.checked,
        ``KeyHash.AtSigCall.trace, ``KeyHash.AtSigCall.operands, ``KeyHash.AtSigCall.bind]),
      (``CoreKeyHash.reachSignature, [``CoreKeyHash.liftHandler, ``KeyHash.reachBoundSigCall,
        ``CoreKeyHash.ThroughHandler.extend, ``CoreKeyHash.signatureCall]),
      (``CoreKeyHash.ReachedCall, [``CoreKeyHash.Observed, ``CoreKeyHash.AtHandler,
        ``CoreKeyHash.SignatureCall, ``Core.Legacy.caller]),
      (``CoreKeyHash.reachedCall, [``CoreKeyHash.reachSignature,
        ``CoreKeyHash.ThroughHandler.witness]),
      (``CoreKeyHash.allCalls, [``CoreKeyHash.reachedCall,
        ``Spend.LegacyHashExample.signedAll, ``Spend.LegacyHashExample.invalidAll])] do
    let direct := (env.find? root).get!.getUsedConstantsAsSet
    for part in required do
      unless direct.contains part do throwError "{root} missing direct edge to {part}"
  let root := ``CoreKeyHash.allCalls
  let used := ((visit env root).run {}).2
  for part in [``CoreKeyHash.reachSignature, ``CoreKeyHash.ThroughHandler.witness,
      ``CoreKeyHash.signatureCall, ``CoreKeyHash.liftHandler, ``CoreKeyHash.positive,
      ``CoreKeyHash.decision, ``CoreKeyHash.liftOperands, ``CoreKeyHash.compareAt,
      ``CoreKeyHash.remove, ``CoreKeyHash.liftHash, ``CoreKeyHash.liftWrite,
      ``CoreSequence.interpreter, ``CoreSequence.release, ``paired_segment_closed,
      ``sailStep_agrees, ``KeyHash.reachBoundSigCall, ``KeyHash.reachSigCall,
      ``KeyHash.reachCheckSig, ``KeyHash.passComparison, ``KeyHash.EqualSuccess.enter,
      ``KeyHash.Entered.invoke, ``KeyHash.AtSigCall.operands, ``KeyHash.AtSigCall.bind,
      ``KeyHash.sigJump, ``KeyHash.AtCompare.test] do
    unless used.contains part do throwError "{root} omits {part}"
  logInfo m!"{root} pairs the two matching key paths through the actual signature helper call."
