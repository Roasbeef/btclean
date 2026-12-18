import SailVerifyKeyHashWriterHashWitness
import Lean

/-!
  # Pairing the regular signing return

  Checked claims:
  * Both finalizers, the checked return and the actual x10 result
    remain on the paired path for every selected method.
  * One caller witnesses the actual writer and returned checker.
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
      (``CoreKeyHash.Writer.Returned, [``Writer.Paired, ``PairedReturnIn]),
      (``CoreKeyHash.Writer.reads, [``ShaReply.reads, ``LegacyWriter.MessagePost.result,
        ``LegacyWriter.MessagePost.bytes]),
      (``CoreKeyHash.Writer.digest, [``Writer.clear, ``Writer.finalize, ``Writer.write,
        ``Writer.Path.paired, ``paired_end_closed, ``CoreSequence.paired]),
      (``CoreKeyHash.Writer.Result, [``Writer.Returned, ``Loaded, ``LegacyWriter.MessagePost,
        ``ShaReply.argument, ``KeyHash.returnedTest, ``BtcLean.Script.Sighash.legacy]),
      (``CoreKeyHash.Writer.ThroughHash, [``Writer.ThroughMessage,
        ``LegacyWriter.Modes.message, ``LegacyWriter.DigestThrough, ``Writer.Result]),
      (``CoreKeyHash.Writer.enterHash, [``Writer.enterMessage, ``Writer.digest,
        ``Writer.Returned.prepend, ``Writer.reads, ``LegacyWriter.Modes.HashThrough]),
      (``CoreKeyHash.Writer.reachHash, [``Writer.enterHash,
        ``LegacyWriter.Modes.reachLegacy_of_weight, ``LegacyWriter.Modes.HashThrough.extend]),
      (``CoreKeyHash.Writer.ThroughHash.witness, [``Writer.ThroughMessage.witness,
        ``LegacyWriter.DigestThrough.witness])] do
    let direct := (env.find? root).get!.getUsedConstantsAsSet
    for part in required do
      unless direct.contains part do throwError "{root} missing direct edge to {part}"
  let root := ``CoreKeyHash.Writer.reachHash
  let used := ((visit env root).run {}).2
  for part in [``Writer.chosen, ``Writer.other, ``Writer.original, ``Writer.blank,
      ``Writer.locking, ``Writer.Path.paired, ``Writer.Service.images,
      ``paired_segment_closed, ``paired_end_closed, ``LegacyWriter.Modes.Sending.doubleHash,
      ``LegacyWriter.DigestFrame.finishAt, ``LegacyWriter.OutputLive.doubleHashAt,
      ``LegacyWriter.MessagePost.resume, ``BtcLean.Script.Sighash.legacy_eq_digest,
      ``KeyHash.reachSelected_of_weight] do
    unless used.contains part do throwError "{root} omits {part}"
  logInfo m!"{root} pairs the checked return and measured digest on each regular signing path."
  let root := ``CoreKeyHash.Writer.ThroughHash.witness
  let used := ((visit env root).run {}).2
  for part in [``Writer.Prefix.witness, ``CoreKeyHash.ThroughOperands.witness,
      ``LegacyWriter.reply_exists, ``LegacyWriter.finalReply_exists,
      ``LegacyWriter.Modes.OutputIteration.witness] do
    unless used.contains part do throwError "{root} omits {part}"
  logInfo m!"{root} instantiates every call on the same selected signing path."
