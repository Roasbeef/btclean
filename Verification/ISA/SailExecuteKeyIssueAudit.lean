import SailExecuteKeyIssueExamples
import Lean

/-!
  # The measured classifier and both parser failure paths

  Checked claims:
  * The actual service functions retain the measured error and
      lead to a zero bit at the common test on both failures.
  * Both failed examples follow the independent Script rule.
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
  let root := ``KeyFixture.issue_of_weight
  let paths := ((visit env root).run {}).2
  for (caller, parts) in [
      (root, [``KeyFixture.route_of_weight, ``KeyFixture.ThroughRoute.extend,
        ``KeyFixture.RoutePath.issues]),
      (``KeyFixture.classifyCall, [``EngineWitness.KeyHash.FreshIssue.caller,
        ``EngineWitness.KeyHash.FreshIssue.ptr, ``EngineWitness.KeyHash.FreshIssue.zero,
        ``EngineWitness.KeyHash.issueExternal, ``EngineWitness.KeyHash.parseIssue,
        ``Execute.callErrorsAs, ``KeyFixture.routeStep]),
      (``KeyFixture.skipVerification, [``EngineWitness.KeyHash.ClassAnswer.kept,
        ``EngineWitness.KeyHash.ClassAnswer.read, ``EngineWitness.KeyHash.ClassAnswer.site,
        ``Execute.skipSigVerifier, ``Execute.savedIssue_read, ``KeyFixture.routeStep]),
      (``KeyFixture.IssuePath.mk, [``EngineWitness.KeyHash.IssueCall,
        ``EngineWitness.KeyHash.FreshIssue, ``EngineWitness.KeyHash.ClassifyCall,
        ``KeyFixture.RouteImages, ``PairedIn, ``EngineWitness.KeyHash.ClassAnswer,
        ``EngineWitness.KeyHash.Skipped]),
      (``KeyFixture.Issues, [``KeyFixture.IssuePath]),
      (``KeyFixture.RoutePath.issues, [``EngineWitness.KeyHash.verifierDataInstalled,
        ``EngineWitness.KeyHash.Routed.failure, ``EngineWitness.KeyHash.Copied.links,
        ``EngineWitness.KeyHash.IssueCall.serve, ``KeyFixture.classifyCall,
        ``EngineWitness.KeyHash.ClassifyCall.serve, ``KeyFixture.skipVerification]),
      (``KeyFixture.Issues.extend, [``KeyFixture.Issues, ``KeyFixture.IssuePath]),
      (``KeyFixture.Issues.responses, [``EngineWitness.KeyHash.issueReply,
        ``EngineWitness.KeyHash.classReply, ``EngineWitness.KeyHash.FreshIssue.reply,
        ``EngineWitness.KeyHash.ClassAnswer.reply, ``KeyFixture.IssuePath.call,
        ``KeyFixture.IssuePath.jump, ``KeyFixture.IssuePath.skip]),
      (``KeyFixture.RouteView.classified, [``KeyFixture.RouteView.accepted,
        ``KeyFixture.RouteView.issue, ``KeyFixture.RouteView.verify,
        ``EngineWitness.KeyHash.ClassifiedThrough]),
      (``KeyFixture.ThroughIssue, [``KeyFixture.ThroughRoute, ``KeyFixture.RouteView,
        ``KeyFixture.Issues]),
      (``KeyFixture.ThroughIssue.extend, [``KeyFixture.ThroughRoute.extend,
        ``KeyFixture.Issues.extend, ``KeyFixture.IssuePath]),
      (``KeyFixture.ThroughIssue.client, [``KeyFixture.ThroughRoute.client,
        ``EngineWitness.KeyHash.CheckSigThroughIn.continueWith,
        ``EngineWitness.KeyHash.Parsed.continueWith, ``KeyFixture.RouteView.classified]),
      (``KeyFixture.IssueRun, [``KeyFixture.RouteRun, ``KeyFixture.RouteView,
        ``KeyFixture.IssuePath]),
      (``KeyFixture.ThroughIssue.witness, [``KeyFixture.ThroughRoute.witness,
        ``KeyFixture.RouteView.accepted, ``KeyFixture.IssueRun, ``KeyFixture.IssueWords,
        ``KeyFixture.IssuePath.skip]),
      (``KeyFixture.IssueAgreement, [``BtcLean.Script.scriptCheck, ``KeyFixture.ThroughIssue,
        ``KeyFixture.IssueRun, ``KeyFixture.IssueWords]),
      (``KeyFixture.issueAgreement_of_weight, [root, ``KeyFixture.ThroughIssue.witness,
        ``BtcLean.Impl.ISA.Spend.scriptCheck_failedParse]),
      (``KeyFixture.issueExamples, [``KeyFixture.IssueAgreement,
        ``BtcLean.Impl.ISA.Spend.LegacyHashExample.emptyAll_fields,
        ``BtcLean.Impl.ISA.Spend.LegacyHashExample.failedKeyAll_fields])] do
    for part in parts do
      unless (env.find? caller).get!.getUsedConstantsAsSet.contains part do
        throwError "{caller} omits direct edge to {part}"
  for part in [``KeyFixture.selected_of_weight, ``KeyFixture.measuredEqual,
      ``KeyFixture.Locking.checkDispatch, ``KeyFixture.CheckPath.operands,
      ``KeyFixture.parserCalls, ``KeyFixture.ParsePath.branch,
      ``EngineWitness.KeyHash.parseReply, ``KeyFixture.parserReturn,
      ``KeyFixture.buildVerifier, ``KeyFixture.leaveConstructor, ``KeyFixture.copyRecord,
      ``KeyFixture.sendRecord, ``Execute.allocateIssue, ``EngineWitness.KeyHash.issueReply,
      ``EngineWitness.KeyHash.IssueCall.serve, ``Execute.callErrorsAs,
      ``EngineWitness.KeyHash.ClassifyCall.bit, ``EngineWitness.KeyHash.ClassifyCall.reply,
      ``EngineWitness.KeyHash.ClassifyCall.serve, ``EngineWitness.KeyHash.classReply,
      ``Execute.skipSigVerifier, ``KeyFixture.routeStep, ``paired_segment, ``paired_return,
      ``sailStep_agrees] do
    unless paths.contains part do throwError "{root} omits {part}"
  for part in [``EngineWitness.KeyHash.Copied.route,
      ``EngineWitness.KeyHash.FreshIssue.classify, ``EngineWitness.KeyHash.ClassAnswer.skip,
      ``EngineWitness.KeyHash.Routed.classified, ``EngineWitness.KeyHash.Skipped.step,
      ``BtcLean.Script.scriptCheck, ``KeyFixture.issueExamples] do
    if paths.contains part then throwError "{root} unexpectedly uses {part}"
  let examples := ((visit env ``KeyFixture.issueExamples).run {}).2
  for part in [root, ``KeyFixture.ThroughBuild.witness, ``KeyFixture.ThroughRoute.witness,
      ``KeyFixture.ThroughIssue.witness, ``KeyFixture.IssueRun, ``KeyFixture.RouteRun,
      ``KeyFixture.IssueWords, ``KeyFixture.issueAgreement_of_weight,
      ``BtcLean.Impl.ISA.Spend.scriptCheck_failedParse] do
    unless examples.contains part do throwError "paired examples omit {part}"
  logInfo m!"{root} pairs failed parses through the handler test at +2054."
