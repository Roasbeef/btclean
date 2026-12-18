import SailVerifyKeyHashCheckerExample
import Lean

/-!
  # Dependencies of the paired RV64 ECDSA method dispatch

  Checked claims:
  * The builder, deletion loop, both encoding returns and indirect
    call use actual permissions, original responses and checked links.
  * The script argument is read at the paired checker entry.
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
      (``CoreKeyHash.Service, [``VerifySequencePool.respond, ``VerifySequencePool.move,
        ``BtcLean.Impl.Btcd.RiscV.DisjointRead, ``Span]),
      (``CoreKeyHash.Service.loaded, [``CoreKeyHash.Service.keeps]),
      (``CoreKeyHash.SigPath.paired, [``CoreSequence.paired, ``CoreSequence.aligned,
        ``CoreKeyHash.Service.even, ``CoreKeyHash.Service.loaded]),
      (``CoreKeyHash.SigPath.returned, [``Returns, ``CoreKeyHash.SigPath.checked]),
      (``CoreKeyHash.inserted, [``CoreKeyHash.shift, ``CoreKeyHash.SigPath.returned]),
      (``CoreKeyHash.header, [``KeyHash.HeaderSteps, ``CoreKeyHash.shift,
        ``CoreKeyHash.inserted]),
      (``CoreKeyHash.payload, [``CoreKeyHash.shift, ``CoreKeyHash.SigPath.returned]),
      (``CoreKeyHash.grow, [``CoreKeyHash.malloc, ``CoreKeyHash.memcpy,
        ``CoreKeyHash.SigPath.returned]),
      (``CoreKeyHash.memcpy, [``KeyHash.memcpyReply, ``CoreKeyHash.serviceCopy]),
      (``CoreKeyHash.builder, [``CoreKeyHash.header, ``CoreKeyHash.inserted,
        ``CoreKeyHash.grow, ``CoreKeyHash.payload, ``KeyHash.BuiltPush.path]),
      (``CoreKeyHash.pushed, [``CoreKeyHash.builder, ``CoreKeyHash.SigPath.paired,
        ``KeyHash.AtPush.script]),
      (``CoreKeyHash.deleteSteps, [``KeyHash.DeleteSteps, ``CoreKeyHash.shift]),
      (``CoreKeyHash.deleted, [``CoreKeyHash.deleteSteps, ``CoreKeyHash.SigPath.returned]),
      (``CoreKeyHash.cleaned, [``CoreKeyHash.releasedPattern, ``CoreKeyHash.SigPath.checked]),
      (``CoreKeyHash.encodingSite, [``CoreKeyHash.builder, ``CoreKeyHash.deleted,
        ``CoreKeyHash.cleaned]),
      (``CoreKeyHash.encodings, [``KeyHash.Encoded.path, ``CoreKeyHash.SigPath.returned]),
      (``CoreKeyHash.checkerCall, [``CoreKeyHash.encodingSite, ``CoreKeyHash.encodings,
        ``CoreKeyHash.signatureCall, ``CoreKeyHash.SigPath.paired]),
      (``CoreKeyHash.CheckerCall.script, [``KeyHash.AtChecker.args,
        ``KeyHash.CodeMemory.length, ``KeyHash.CodeMemory.code, ``ShaReply.reads]),
      (``CoreKeyHash.reachCheckerCall, [``CoreKeyHash.liftHandler, ``KeyHash.reachChecker,
        ``CoreKeyHash.checkerCall, ``CoreKeyHash.CheckerCall.script]),
      (``CoreKeyHash.ReachedChecker, [``CoreKeyHash.Observed, ``CoreKeyHash.AtHandler,
        ``CoreKeyHash.CheckerCall, ``Core.Legacy.caller]),
      (``CoreKeyHash.reachedChecker, [``CoreKeyHash.reachCheckerCall,
        ``CoreKeyHash.ThroughHandler.witness]),
      (``CoreKeyHash.allCheckers, [``CoreKeyHash.reachedChecker,
        ``Spend.LegacyHashExample.signedAll, ``Spend.LegacyHashExample.invalidAll])] do
    let direct := (env.find? root).get!.getUsedConstantsAsSet
    for part in required do
      unless direct.contains part do throwError "{root} missing direct edge to {part}"
  let root := ``CoreKeyHash.allCheckers
  let used := ((visit env root).run {}).2
  for part in [``CoreKeyHash.ThroughHandler.witness, ``CoreKeyHash.signatureCall,
      ``CoreKeyHash.positive, ``CoreKeyHash.decision, ``CoreKeyHash.liftOperands,
      ``CoreKeyHash.liftHash, ``CoreKeyHash.encodings, ``CoreKeyHash.cleaned,
      ``CoreKeyHash.deleted, ``CoreKeyHash.builder, ``CoreKeyHash.grow, ``CoreKeyHash.memcpy,
      ``CoreKeyHash.malloc, ``CoreKeyHash.payload, ``CoreKeyHash.shift,
      ``CoreKeyHash.releasedPattern, ``CoreKeyHash.Service.keeps,
      ``CoreKeyHash.CheckerCall.script, ``CoreSequence.paired, ``paired_segment_closed,
      ``sailStep_agrees, ``KeyHash.reachChecker, ``KeyHash.Encoded.dispatch,
      ``KeyHash.AtEncoding.check, ``KeyHash.reachSignaturePush, ``KeyHash.reachEncodingSite,
      ``KeyHash.callChecker, ``KeyHash.memcpyReply, ``KeyHash.byWidth,
      ``VerifySequencePool.respond, ``Spend.keyHashCode] do
    unless used.contains part do throwError "{root} omits {part}"
  logInfo m!"{root} pairs both signatures through the virtual checker call."
