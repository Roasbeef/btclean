import SailExecuteKeyShaExamples
import Lean

/-!
  # Dependencies of the selected RV64 SHA-256 and RIPEMD-160 calls

  Checked claims:
  * The actual SHA-256 caller and return are paired through the
    linked wrapper, its receiver initialization and Write request.
  * Both examples read the same slices measured at these requests.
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
  let root := ``KeyFixture.write_of_weight
  let paths := ((visit env root).run {}).2
  for (caller, parts) in [
      (root, [``KeyFixture.sha_of_weight, ``KeyFixture.ShaSelected.serve,
        ``KeyFixture.ShaSelected.respond, ``KeyFixture.RipemdSelected.write,
        ``BtcLean.Impl.ISA.Spend.TxLimits.of_weight]),
      (``KeyFixture.sha_of_weight, [``KeyFixture.hash_of_weight,
        ``KeyFixture.HashSelected.sha]),
      (``KeyFixture.HashSelected.sha, [``EngineWitness.KeyHash.verifierInstalled,
        ``KeyFixture.toSha, ``KeyFixture.ShaInvoke.client, ``KeyFixture.ShaInvoke.readable,
        ``EngineWitness.KeyHash.ShaAt.request]),
      (``KeyFixture.shaLoaded, [``KeyFixture.hashFetches, ``KeyFixture.trampolineFetches,
        ``EngineWitness.DigestLayout.codeIn]),
      (``KeyFixture.toSha, [``KeyFixture.shaLoaded, ``KeyFixture.shaGap, ``Execute.invokeSha,
        ``Execute.shaStores_saved, ``Execute.shaStores_zero, ``paired_segment,
        ``PushFixture.ordinary]),
      (``KeyFixture.ShaInvoke.client, [``Execute.shaStores_framed,
        ``EngineWitness.KeyHash.HashAt.views, ``EngineWitness.DigestLayout.codeIn]),
      (``KeyFixture.ShaSelected.serve, [``EngineWitness.KeyHash.ShaRequest.serve]),
      (``KeyFixture.ShaSelected.respond, [``EngineWitness.KeyHash.verifierInstalled,
        ``EngineWitness.KeyHash.ShaAt.finish, ``KeyFixture.copySha,
        ``KeyFixture.Copied.client]),
      (``KeyFixture.copySha, [``Execute.invokeRipemd, ``KeyFixture.hashFetches, ``oneSegment,
        ``KeyFixture.textAllowed, ``EngineWitness.KeyHash.ShaAnswer.digest]),
      (``KeyFixture.Copied.client, [``EngineWitness.KeyHash.ripemdCodeIn,
        ``EngineWitness.DigestLayout.guardIn, ``EngineWitness.KeyHash.RipemdCode.after]),
      (``KeyFixture.RipemdSelected.write, [``KeyFixture.toWrite, ``KeyFixture.Writing.client,
        ``EngineWitness.KeyHash.WriteAt.request]),
      (``KeyFixture.toWrite, [``Execute.invokeWrite, ``Execute.beforeWrite_framed,
        ``Execute.beforeWrite_saved, ``KeyFixture.ripemdFetches, ``oneSegment,
        ``KeyFixture.textAllowed, ``EngineWitness.KeyHash.RipemdCall.digest]),
      (``KeyFixture.Writing.client, [``EngineWitness.KeyHash.RipemdCode.after,
        ``EngineWitness.KeyHash.WriteCall.effect]),
      (``oneSegment, [``paired_segment, ``singleImageFamily]),
      (``KeyFixture.WriteThrough.witness, [``KeyFixture.WriteSelected,
        ``EngineWitness.KeyHash.shaReply]),
      (``KeyFixture.WriteSelected.arguments, [``EngineWitness.KeyHash.WriteCall.words,
        ``EngineWitness.KeyHash.WriteCall.digest, ``EngineWitness.KeyHash.ShaCall.ptr]),
      (``KeyFixture.WriteSelected.reads, [``KeyFixture.WriteSelected.arguments,
        ``BtcLean.Impl.ISA.ShaReply.reads]),
      (``KeyFixture.writeExamples, [
        ``BtcLean.Impl.ISA.Spend.LegacyHashExample.signedAll_fields,
        ``BtcLean.Impl.ISA.Spend.LegacyHashExample.invalidAll_fields,
        ``BtcLean.Impl.ISA.Spend.LegacyHashExample.all_preimages])] do
    for part in parts do
      unless (env.find? caller).get!.getUsedConstantsAsSet.contains part do
        throwError "{caller} omits direct edge to {part}"
  for part in [``KeyFixture.selected_of_weight, ``KeyFixture.Paired.allocate,
      ``KeyFixture.Requested.invoke, ``EngineWitness.KeyHash.ShaRequest.reply,
      ``EngineWitness.KeyHash.ShaAt.answer, ``EngineWitness.KeyHash.ShaAt.digest,
      ``BtcLean.Impl.ISA.ShaReply.digest, ``Execute.ripemdEnter, ``Execute.ripemdClear,
      ``Execute.ripemdBuffer, ``Execute.ripemdWrite, ``Execute.ripemdInitial,
      ``paired_newEngine, ``sailStep_agrees] do
    unless paths.contains part do throwError "{root} omits {part}"
  for part in [``EngineWitness.KeyHash.HashAt.toSha, ``EngineWitness.KeyHash.AfterSha.invoke,
      ``EngineWitness.KeyHash.AfterSha.arrive, ``EngineWitness.KeyHash.RipemdAt.invoke,
      ``EngineWitness.KeyHash.RipemdAt.toWrite, ``EngineWitness.KeyHash.WriteAt.finish,
      ``BtcLean.Script.scriptCheck, ``KeyFixture.writeExamples] do
    if paths.contains part then throwError "{root} unexpectedly uses {part}"
  let examples := ((visit env ``KeyFixture.writeExamples).run {}).2
  for part in [root, ``KeyFixture.WriteThrough.witness, ``KeyFixture.WriteSelected.reads,
      ``KeyFixture.WriteSelected.arguments, ``BtcLean.Impl.ISA.ShaReply.reads] do
    unless examples.contains part do throwError "paired examples omit {part}"
  logInfo m!"{root} pairs the selected key through RIPEMD-160 Write entry."
