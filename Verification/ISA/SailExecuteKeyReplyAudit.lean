import SailExecuteKeyReplyExamples
import Lean

/-!
  # Both parser answers and the original value parser RET

  Checked claims:
  * The measured parser branches use the exact key and prefix.
  * The four examples retain concrete response witnesses and the
      original return words before signature verification.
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
  let root := ``KeyFixture.reply_of_weight
  let paths := ((visit env root).run {}).2
  for (caller, parts) in [
      (root, [``KeyFixture.parse_of_weight, ``KeyFixture.ThroughParse.extend,
        ``KeyFixture.ParsePath.replies, ``KeyFixture.ParserReplies.extend,
        ``KeyFixture.parserReturn, ``KeyFixture.ParsePath.returned,
        ``EngineWitness.KeyHash.verifierDataInstalled]),
      (``KeyFixture.KeyBranch, [``EngineWitness.KeyHash.ParseAnswer, ``KeyFixture.ValueSteps,
        ``EngineWitness.KeyHash.ParseRequest, ``EngineWitness.KeyHash.EncodingState,
        ``EngineWitness.KeyHash.ParseFrame, ``BtcLean.Impl.ISA.Spend.keyParses,
        ``List.dropLast]),
      (``KeyFixture.ParsePath.branch, [``EngineWitness.KeyHash.KeyParserEntry.answer,
        ``EngineWitness.KeyHash.parseAnswer, ``Execute.branchKey,
        ``KeyFixture.parseValuesFetches, ``oneSegment,
        ``EngineWitness.KeyHash.ParseFrame.after,
        ``EngineWitness.KeyHash.EncodingState.request]),
      (``KeyFixture.ParserReplies, [``EngineWitness.KeyHash.ParseRequest,
        ``KeyFixture.KeyBranch, ``KeyFixture.SignatureReply]),
      (``KeyFixture.SignatureReply, [``EngineWitness.KeyHash.ParseExit,
        ``EngineWitness.KeyHash.ParseAnswer, ``BtcLean.Impl.ISA.Spend.keyParses,
        ``BtcLean.Impl.ISA.Spend.signatureParses]),
      (``KeyFixture.ParsePath.replies, [``KeyFixture.ParsePath.branch,
        ``EngineWitness.KeyHash.EncodingState.parseSignature,
        ``EngineWitness.KeyHash.KeyParserEntry.request]),
      (``KeyFixture.ParserReplies.witness, [``KeyFixture.ParserReplies,
        ``KeyFixture.SignatureReply, ``KeyFixture.KeyBranch]),
      (``KeyFixture.ParserReplies.resume, [``EngineWitness.KeyHash.parseReply,
        ``EngineWitness.KeyHash.ParseAnswer.reply, ``KeyFixture.ParserReplies]),
      (``KeyFixture.ParserReplies.extend, [``KeyFixture.ParserReplies,
        ``EngineWitness.KeyHash.ParseExit]),
      (``KeyFixture.ParserReplies.client, [``KeyFixture.ParserReplies,
        ``EngineWitness.KeyHash.Parsed]),
      (``KeyFixture.ParserReturn, [``EngineWitness.KeyHash.ParseReturned, ``PairedReturn,
        ``BtcLean.Impl.ISA.SpendImages.btcdRV64ParseBaseSigAndPubkey]),
      (``KeyFixture.parserReturn, [``EngineWitness.KeyHash.parseIssue, ``Execute.parseError,
        ``Execute.parseResult, ``KeyFixture.returnPair, ``KeyFixture.parseValuesFetches,
        ``EngineWitness.KeyHash.EncodingState.saved]),
      (``KeyFixture.ParsePath.returned, [``EngineWitness.KeyHash.ParseReturned.caller,
        ``EngineWitness.KeyHash.ParseReturned.fixed,
        ``EngineWitness.KeyHash.EncodingState.slice, ``EngineWitness.KeyHash.transactionKept,
        ``BtcLean.Impl.ISA.Spend.TxFixture.bodyAt, ``BtcLean.Impl.ISA.ShaReply.reads]),
      (``KeyFixture.ReplyView, [``BtcLean.Impl.ISA.Spend.keyParses,
        ``BtcLean.Impl.ISA.Spend.signatureParses, ``EngineWitness.KeyHash.ParseIssue,
        ``BtcLean.Impl.ISA.ShaReply.argument, ``BtcLean.Impl.ISA.Spend.TxFixture.BodyAt]),
      (``KeyFixture.ThroughReply, [``KeyFixture.ThroughParse, ``KeyFixture.ParserReplies,
        ``KeyFixture.ParserReturn]),
      (``KeyFixture.ThroughReply.extend, [``KeyFixture.ThroughParse.extend,
        ``KeyFixture.ParserReplies.extend]),
      (``KeyFixture.ThroughReply.client, [``KeyFixture.ThroughParse.client,
        ``EngineWitness.KeyHash.CheckSigThroughIn.continueWith,
        ``KeyFixture.ParserReplies.client, ``EngineWitness.KeyHash.Parsed.continueWith]),
      (``KeyFixture.ThroughReply.witness, [``KeyFixture.ThroughParse.witness,
        ``KeyFixture.ParserReplies.witness, ``KeyFixture.ParsePath.reads,
        ``KeyFixture.ReplyRun]),
      (``KeyFixture.ThroughReply.responses, [``KeyFixture.ThroughParse.extend,
        ``KeyFixture.ParserReplies.resume, ``EngineWitness.KeyHash.parseReply]),
      (``KeyFixture.ReplyRun, [``KeyFixture.VerifyRun, ``KeyFixture.CheckPath,
        ``KeyFixture.OperandPath, ``KeyFixture.ParsePath, ``KeyFixture.ParseView,
        ``KeyFixture.KeyBranch, ``KeyFixture.SignatureReply, ``KeyFixture.ParserReturn]),
      (``KeyFixture.ReplyRun.rejected, [``EngineWitness.KeyHash.ParseReturned.rejected]),
      (``KeyFixture.ReplyView.words, [``KeyFixture.ReplyView, ``KeyFixture.ReplyWords]),
      (``KeyFixture.replyExamples, [``KeyFixture.ReplyExample,
        ``BtcLean.Impl.ISA.Spend.LegacyHashExample.signedAll_fields,
        ``BtcLean.Impl.ISA.Spend.LegacyHashExample.invalidAll_fields,
        ``BtcLean.Impl.ISA.Spend.LegacyHashExample.emptyAll_fields,
        ``BtcLean.Impl.ISA.Spend.LegacyHashExample.failedKeyAll_fields])] do
    for part in parts do
      unless (env.find? caller).get!.getUsedConstantsAsSet.contains part do
        throwError "{caller} omits direct edge to {part}"
  for part in [``KeyFixture.selected_of_weight, ``KeyFixture.measuredEqual,
      ``KeyFixture.Locking.checkDispatch, ``KeyFixture.CheckPath.operands,
      ``KeyFixture.parserCalls, ``KeyFixture.encodingCall, ``KeyFixture.policySteps,
      ``KeyFixture.ParsePath.branch, ``EngineWitness.KeyHash.KeyParserEntry.request,
      ``EngineWitness.KeyHash.EncodingState.request, ``EngineWitness.KeyHash.parseAnswer,
      ``EngineWitness.KeyHash.signatureAnswer, ``EngineWitness.KeyHash.parseReply,
      ``EngineWitness.KeyHash.parseEffect, ``BtcLean.Impl.ISA.Spend.keyParses,
      ``BtcLean.Impl.ISA.Spend.signatureParses, ``BtcLean.Impl.ISA.ShaReply.argument,
      ``Execute.branchKey, ``Execute.parseError, ``Execute.parseResult,
      ``EngineWitness.KeyHash.parseIssue, ``EngineWitness.KeyHash.verifierDataInstalled,
      ``EngineWitness.KeyHash.ParseReturned.fixed, ``KeyFixture.returnPair, ``paired_segment,
      ``paired_return, ``sailStep_agrees] do
    unless paths.contains part do throwError "{root} omits {part}"
  for part in [``EngineWitness.KeyHash.verifierParsed,
      ``EngineWitness.KeyHash.verifierReturned, ``EngineWitness.KeyHash.KeyParserEntry.branch,
      ``EngineWitness.KeyHash.ParseExit.returns, ``EngineWitness.KeyHash.verifierRecord,
      ``EngineWitness.KeyHash.ParseReturned.choose, ``KeyFixture.Locking.reject,
      ``BtcLean.Script.scriptCheck, ``KeyFixture.replyExamples] do
    if paths.contains part then throwError "{root} unexpectedly uses {part}"
  let examples := ((visit env ``KeyFixture.replyExamples).run {}).2
  for part in [root, ``KeyFixture.ThroughParse.witness, ``KeyFixture.ThroughReply.witness,
      ``KeyFixture.ParserReplies.witness, ``KeyFixture.ReplyRun.rejected,
      ``EngineWitness.KeyHash.ParseReturned.rejected,
      ``BtcLean.Impl.ISA.Spend.verifyEncoded_of_failed_parse, ``KeyFixture.ReplyView.words,
      ``KeyFixture.ReplyRun, ``KeyFixture.ReplyWords] do
    unless examples.contains part do throwError "paired examples omit {part}"
  logInfo m!"{root} pairs the actual parser returns before ECDSA verification."
