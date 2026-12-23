import SailExecuteKeyRouteExamples
import Lean

/-!
  # The paired CHECKSIG moves and both actual callees

  Checked claims:
  * The same error tag supplies the linked verifier receiver or
      the typed error allocation under the measured service choices.
  * All four caller examples have witnesses with actual arguments.
-/

open Lean BtcLean.Impl.ISA.RV64 BtcLean.Impl.ISA.RV64.SailCheck

private partial def visit (env : Environment) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  if let some c := env.find? n then
    for child in c.getUsedConstantsAsSet do visit env child

set_option maxRecDepth 65536 in
run_cmd do
  let env ← getEnv
  let root := ``KeyFixture.route_of_weight
  let paths := ((visit env root).run {}).2
  for (caller, parts) in [
      (root, [``KeyFixture.build_of_weight, ``KeyFixture.ThroughBuild.extend,
        ``KeyFixture.BuildPath.route, ``KeyFixture.RoutePath.read]),
      (``KeyFixture.routeLoaded, [``EngineWitness.KeyHash.RouteCode.handler,
        ``EngineWitness.KeyHash.RouteCode.allocJump,
        ``EngineWitness.KeyHash.RouteCode.classJump, ``KeyFixture.checkSigFetches]),
      (``KeyFixture.routeStep, [``KeyFixture.routeAllowed, ``KeyFixture.routeGap,
        ``KeyFixture.routeLoaded, ``paired_segment]),
      (``KeyFixture.copyRecord, [``EngineWitness.KeyHash.Constructed.savedCaller,
        ``Execute.moveVerifier, ``Execute.inspectInterface,
        ``EngineWitness.KeyHash.verifierMoves_saved, ``KeyFixture.routeStep]),
      (``KeyFixture.sendRecord, [``Execute.callSigVerifier, ``Execute.allocateIssue,
        ``EngineWitness.KeyHash.savedIssue_kept, ``EngineWitness.KeyHash.RouteCode.after,
        ``KeyFixture.routeStep]),
      (``KeyFixture.RoutePath.mk, [``EngineWitness.KeyHash.Copied, ``KeyFixture.RouteImages,
        ``EngineWitness.KeyHash.Routed, ``PairedIn]),
      (``KeyFixture.BuildPath.route, [``EngineWitness.KeyHash.verifierInstalled,
        ``EngineWitness.KeyHash.verifierDataInstalled,
        ``EngineWitness.KeyHash.verifierExtrasInstalled, ``EngineWitness.KeyHash.routeCode,
        ``KeyFixture.copyRecord, ``KeyFixture.sendRecord,
        ``EngineWitness.KeyHash.RouteCode.after, ``EngineWitness.KeyHash.Constructed.kept,
        ``EngineWitness.KeyHash.Copied.kept]),
      (``KeyFixture.ReceiverView, [``KeyFixture.stackItem, ``List.dropLast,
        ``BtcLean.Script.payToPubKeyHashScript, ``BtcLean.Impl.ISA.Spend.TxFixture.BodyAt]),
      (``KeyFixture.RoutePath.receiver, [``EngineWitness.KeyHash.Routed.receiver,
        ``EngineWitness.KeyHash.Routed.transaction, ``EngineWitness.KeyHash.Routed.slices,
        ``EngineWitness.KeyHash.Routed.program, ``BtcLean.Impl.ISA.ShaReply.reads]),
      (``KeyFixture.RouteView.mk, [``BtcLean.Impl.ISA.Spend.TxFixture.BodyAt,
        ``BtcLean.Impl.ISA.Spend.keyParses, ``BtcLean.Impl.ISA.Spend.signatureParses,
        ``EngineWitness.KeyHash.SigVerifierCall, ``KeyFixture.ReceiverView,
        ``EngineWitness.KeyHash.IssueCall, ``BtcLean.Impl.ISA.ScriptErrorInfo,
        ``EngineWitness.KeyHash.ParseIssue]),
      (``KeyFixture.RoutePath.read, [``KeyFixture.RoutePath.receiver,
        ``EngineWitness.KeyHash.Copied.transaction, ``EngineWitness.KeyHash.Copied.accepted,
        ``EngineWitness.KeyHash.Copied.rejected, ``EngineWitness.KeyHash.Routed.failure,
        ``EngineWitness.KeyHash.verifierDataInstalled]),
      (``EngineWitness.KeyHash.Copied.rejected,
        [``EngineWitness.KeyHash.Copied.rejectedWith]),
      (``EngineWitness.KeyHash.Routed.failure,
        [``EngineWitness.KeyHash.Routed.failureWith]),
      (``EngineWitness.KeyHash.Routed.failureWith,
        [``EngineWitness.KeyHash.Copied.rejectedWith]),
      (``EngineWitness.KeyHash.Copied.rejectedWith,
        [``EngineWitness.KeyHash.Constructed.rejectedWith]),
      (``EngineWitness.KeyHash.Constructed.rejectedWith,
        [``EngineWitness.KeyHash.VerifierRecord.rejectedWith]),
      (``EngineWitness.KeyHash.VerifierRecord.rejectedWith,
        [``EngineWitness.KeyHash.ParseReturned.rejectedWith]),
      (``EngineWitness.KeyHash.ParseReturned.rejected,
        [``EngineWitness.KeyHash.ParseReturned.rejectedWith]),
      (``KeyFixture.ThroughRoute, [``KeyFixture.ThroughBuild, ``KeyFixture.RoutePath]),
      (``KeyFixture.ThroughRoute.extend, [``KeyFixture.ThroughBuild.extend,
        ``KeyFixture.RoutePath]),
      (``KeyFixture.ThroughRoute.client, [``KeyFixture.ThroughBuild.client,
        ``EngineWitness.KeyHash.CheckSigThroughIn.continueWith,
        ``EngineWitness.KeyHash.Parsed.continueWith, ``KeyFixture.RoutePath.copy,
        ``KeyFixture.RoutePath.call]),
      (``KeyFixture.RouteRun, [``KeyFixture.BuildRun, ``KeyFixture.RoutePath]),
      (``KeyFixture.ThroughRoute.witness, [``KeyFixture.ThroughBuild.witness,
        ``KeyFixture.RouteRun]),
      (``KeyFixture.RouteView.words, [``KeyFixture.RouteView.accepted,
        ``KeyFixture.RouteView.verify, ``KeyFixture.RouteView.issue, ``KeyFixture.RouteWords]),
      (``KeyFixture.routeExamples, [``KeyFixture.RouteExample,
        ``BtcLean.Impl.ISA.Spend.LegacyHashExample.signedAll_fields,
        ``BtcLean.Impl.ISA.Spend.LegacyHashExample.invalidAll_fields,
        ``BtcLean.Impl.ISA.Spend.LegacyHashExample.emptyAll_fields,
        ``BtcLean.Impl.ISA.Spend.LegacyHashExample.failedKeyAll_fields])] do
    for part in parts do
      unless (env.find? caller).get!.getUsedConstantsAsSet.contains part do
        throwError "{caller} omits direct edge to {part}"
  for part in [``KeyFixture.selected_of_weight, ``KeyFixture.measuredEqual,
      ``KeyFixture.Locking.checkDispatch, ``KeyFixture.CheckPath.operands,
      ``KeyFixture.parserCalls, ``KeyFixture.ParsePath.branch,
      ``EngineWitness.KeyHash.parseReply, ``KeyFixture.parserReturn,
      ``KeyFixture.buildVerifier, ``KeyFixture.leaveConstructor, ``Execute.moveVerifier,
      ``Execute.inspectInterface, ``Execute.callSigVerifier, ``Execute.allocateIssue,
      ``KeyFixture.checkSigFetches, ``EngineWitness.KeyHash.Copied.transaction,
      ``EngineWitness.KeyHash.Routed.transaction, ``EngineWitness.KeyHash.Routed.program,
      ``EngineWitness.KeyHash.Copied.rejected, ``EngineWitness.KeyHash.Routed.failure,
      ``EngineWitness.KeyHash.Copied.rejectedWith,
      ``EngineWitness.KeyHash.Routed.failureWith,
      ``EngineWitness.KeyHash.Constructed.rejectedWith,
      ``EngineWitness.KeyHash.VerifierRecord.rejectedWith,
      ``EngineWitness.KeyHash.ParseReturned.rejectedWith,
      ``BtcLean.Impl.ISA.Spend.verifyEncoded_of_failed_parse, ``KeyFixture.returnPair,
      ``paired_segment, ``paired_return, ``sailStep_agrees] do
    unless paths.contains part do throwError "{root} omits {part}"
  for part in [``EngineWitness.KeyHash.ParseReturned.choose,
      ``EngineWitness.KeyHash.VerifierSelected.record,
      ``EngineWitness.KeyHash.VerifierRecord.construct,
      ``EngineWitness.KeyHash.Emptied.returns, ``EngineWitness.KeyHash.verifierConstructed,
      ``EngineWitness.KeyHash.Constructed.resume, ``EngineWitness.KeyHash.verifierCopied,
      ``EngineWitness.KeyHash.Copied.route, ``EngineWitness.KeyHash.verifierRouted,
      ``BtcLean.Script.scriptCheck, ``KeyFixture.routeExamples] do
    if paths.contains part then throwError "{root} unexpectedly uses {part}"
  let examples := ((visit env ``KeyFixture.routeExamples).run {}).2
  for part in [root, ``KeyFixture.ThroughBuild.witness, ``KeyFixture.ThroughRoute.witness,
      ``KeyFixture.RouteView.words, ``KeyFixture.RouteRun, ``KeyFixture.BuildRun,
      ``KeyFixture.ReplyRun, ``KeyFixture.RoutePath.read, ``KeyFixture.ParserReplies.witness] do
    unless examples.contains part do throwError "paired examples omit {part}"
  logInfo m!"{root} pairs the copied receiver and the error allocation call."
