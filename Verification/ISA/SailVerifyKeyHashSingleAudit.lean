import SailVerifyKeyHashSingleExample
import Lean

/-!
  # Dependencies of the paired RV64 checker hash paths

  Checked claims:
  * The method and selected caller reach the checked hash entry.
  * Both missing-output cases resume from the returned digest
    with the same witnessed comparison, handler and checker.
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
      (``CoreKeyHash.transferKey, [``KeyHash.keyCopyReply, ``CoreKeyHash.serviceCopy]),
      (``CoreKeyHash.transferSignature, [``CoreSequence.bulk, ``CoreKeyHash.SigPath.checked]),
      (``CoreKeyHash.allocateSignature, [``KeyHash.CheckerAllocated.path,
        ``CoreKeyHash.transferKey]),
      (``CoreKeyHash.copiedSignature, [``KeyHash.CheckerTransferred.path,
        ``CoreKeyHash.transferSignature]),
      (``CoreKeyHash.HashSite, [``CoreKeyHash.CheckerCall, ``KeyHash.AtSignatureHash,
        ``CoreKeyHash.PairedSig, ``Loaded]),
      (``CoreKeyHash.hashSite, [``CoreKeyHash.allocateSignature,
        ``CoreKeyHash.copiedSignature, ``CoreKeyHash.checkerCall,
        ``CoreKeyHash.SigPath.paired]),
      (``CoreKeyHash.reachSelected, [``CoreKeyHash.liftHandler,
        ``KeyHash.reachSelected_of_weight, ``CoreKeyHash.hashSite, ``KeyHash.SelectedHash,
        ``KeyHash.localTest]),
      (``CoreKeyHash.SigReturn, [``CoreKeyHash.PairedSig, ``PairedReturnIn]),
      (``CoreKeyHash.ending, [``CoreSequence.finish, ``CoreKeyHash.SigPath.paired,
        ``CoreSequence.paired, ``CoreSequence.aligned]),
      (``CoreKeyHash.constant, [``KeyHash.legacyCopyReply, ``CoreKeyHash.serviceCopy]),
      (``CoreKeyHash.single, [``CoreKeyHash.constant, ``CoreKeyHash.ending,
        ``KeyHash.SinglePath]),
      (``CoreKeyHash.bytes, [``KeyHash.HashPost.bytes, ``ShaReply.reads]),
      (``CoreKeyHash.SingleCall, [``Core.Legacy.caller, ``CoreKeyHash.HashSite,
        ``KeyHash.CheckerResumed, ``CoreKeyHash.SigReturn, ``KeyHash.returnedTest,
        ``ShaReply.argument]),
      (``CoreKeyHash.pairedSingle, [``CoreKeyHash.hashSite, ``CoreKeyHash.single,
        ``CoreKeyHash.bytes]),
      (``CoreKeyHash.reachSingle, [``CoreKeyHash.liftHandler, ``KeyHash.reachSingle_of_weight,
        ``CoreKeyHash.pairedSingle]),
      (``CoreKeyHash.ReturnedSingle, [``CoreKeyHash.Observed, ``CoreKeyHash.AtHandler,
        ``CoreKeyHash.SingleCall, ``Core.Legacy.caller]),
      (``CoreKeyHash.returnedSingle, [``CoreKeyHash.ThroughHandler.witness,
        ``CoreKeyHash.reachSingle, ``BtcLean.Script.Sighash.legacy_single_bug]),
      (``CoreKeyHash.returnedSingles, [``CoreKeyHash.returnedSingle,
        ``Spend.LegacyHashExample.signedSingle_accepts,
        ``Spend.LegacyHashExample.invalidSingle_rejects])] do
    let direct := (env.find? root).get!.getUsedConstantsAsSet
    for part in required do
      unless direct.contains part do throwError "{root} missing direct edge to {part}"
  let root := ``CoreKeyHash.reachSelected
  let used := ((visit env root).run {}).2
  for part in [``CoreKeyHash.liftOperands, ``CoreKeyHash.positive,
      ``CoreKeyHash.signatureCall, ``CoreKeyHash.builder, ``CoreKeyHash.deleted,
      ``CoreKeyHash.encodings, ``CoreKeyHash.checkerCall, ``CoreKeyHash.transferKey,
      ``CoreKeyHash.transferSignature, ``KeyHash.reachSignatureHash, ``CoreSequence.paired,
      ``paired_segment_closed, ``sailStep_agrees] do
    unless used.contains part do throwError "{root} omits {part}"
  logInfo m!"{root} pairs all legacy methods to entry."
  let root := ``CoreKeyHash.returnedSingles
  let used := ((visit env root).run {}).2
  for part in [``CoreKeyHash.liftHash, ``CoreKeyHash.ThroughHandler.witness,
      ``CoreKeyHash.positive, ``CoreKeyHash.signatureCall, ``CoreKeyHash.builder,
      ``CoreKeyHash.deleted, ``CoreKeyHash.checkerCall, ``CoreKeyHash.transferKey,
      ``CoreKeyHash.transferSignature, ``CoreKeyHash.hashSite, ``CoreKeyHash.ending,
      ``CoreKeyHash.constant, ``CoreKeyHash.bytes, ``CoreSequence.finish,
      ``paired_segment_closed, ``sailStep_agrees, ``VerifySequencePool.respond,
      ``KeyHash.reachSelected_of_weight, ``KeyHash.HashPost.resume,
      ``KeyHash.CheckerResumed.test, ``Core.Legacy.Readback.resultTest_eq] do
    unless used.contains part do throwError "{root} omits {part}"
  logInfo m!"{root} pairs the 32-byte return and expected test."
