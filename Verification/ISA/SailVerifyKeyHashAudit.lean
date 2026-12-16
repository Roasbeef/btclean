import SailVerifyKeyHash
import Lean

/-!
  # Dependencies of the paired RV64 key-hash caller

  Checked claims:
  * The paired proof uses both interpreter calls, the selected
    growth branch, the bound fill and the checked constructor.
  * The signed transaction reads its actual key from this call.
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
      (``CoreKeyHash.duplicate, [``CoreSequence.allocate, ``CoreDup.copy,
        ``CoreSequence.checked, ``CoreSequence.fullCalls, ``CoreSequence.release]),
      (``CoreKeyHash.installed, [``CoreSplit.initial, ``Core.SplitScript.frame,
        ``VerifySequenceFixture.ordered, ``EngineWitness.Segment.mappedWith]),
      (``CoreKeyHash.enter, [``CoreKeyHash.installed, ``CoreSequence.interpreter,
        ``CoreSequence.paired, ``CoreSequence.fills, ``CoreSequence.aligned,
        ``CoreKeyHash.duplicate]),
      (``CoreKeyHash.tailPath, [``CoreSequence.paired, ``CoreSequence.checked,
        ``VerifySequencePool.fillTail]),
      (``CoreKeyHash.liftWrite, [``CoreKeyHash.enter, ``CoreKeyHash.tailPath,
        ``CoreSequence.paired, ``CoreSequence.checked, ``CoreSequence.External.even]),
      (``CoreKeyHash.reach, [``KeyHash.callWrite, ``CoreKeyHash.liftWrite]),
      (``CoreKeyHash.PairedWrite.payload, [``ShaReply.reads, ``KeyHash.Writing.data,
        ``KeyHash.Writing.length, ``KeyHash.Writing.item]),
      (``CoreKeyHash.selected, [``Core.Legacy.caller, ``CoreKeyHash.reach,
        ``CoreKeyHash.PairedWrite.payload, ``KeyHash.Writing.link, ``KeyHash.Writing.target]),
      (``CoreKeyHash.signed, [``CoreKeyHash.selected, ``Spend.LegacyHashExample.signedAll])] do
    let direct := (env.find? root).get!.getUsedConstantsAsSet
    for part in required do
      unless direct.contains part do throwError "{root} missing direct edge to {part}"
  let root := ``CoreKeyHash.signed
  let used := ((visit env root).run {}).2
  for part in [``CoreSequence.fetches, ``CoreSequence.gap, ``CoreSequence.External.keeps,
      ``CoreSequence.reached, ``CoreSequence.transfer, ``CoreSequence.fullCalls,
      ``CoreSequence.finish, ``VerifySequencePool.ordinary, ``paired_segment_closed,
      ``paired_end_closed, ``sailStep_agrees, ``KeyHash.enterHash, ``KeyHash.acquire,
      ``KeyHash.BufferAt.tail, ``KeyHash.BufferAt.publish, ``KeyHash.beginSha,
      ``KeyHash.callSha, ``KeyHash.AtCtor.initialize, ``KeyHash.writeEntry,
      ``CoreKeyHash.liftWrite, ``CoreKeyHash.tailPath, ``CoreKeyHash.enter,
      ``CoreKeyHash.duplicate, ``ShaReply.reads] do
    unless used.contains part do throwError "{root} omits {part}"
  logInfo m!"{root} pairs the public verifier through the copied key's SHA-256 Write request."
