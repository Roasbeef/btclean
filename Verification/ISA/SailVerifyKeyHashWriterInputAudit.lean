import SailVerifyKeyHashWriterWitness
import Lean

/-!
  # Pairing all responses to the regular input prefix

  Checked claims:
  * Every permitted sender reaches the paired +690 position.
  * The concrete witness uses admitted responses at the same slots.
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
      (``CoreKeyHash.Writer.writeImages, [``CoreKeyHash.codeKept, ``CoreKeyHash.codeGap,
        ``Core.Sha.extendFramed, ``LegacyWriter.Request.stack]),
      (``CoreKeyHash.Writer.finalImages, [``CoreKeyHash.codeKept, ``CoreKeyHash.codeGap,
        ``Core.Sha.finalizeRead, ``LegacyWriter.FinalRequest.stack]),
      (``CoreKeyHash.Writer.clearImages, [``CoreKeyHash.codeKept, ``CoreKeyHash.codeGap,
        ``LegacyWriter.ClearRequest.cleared]),
      (``CoreKeyHash.Writer.Service, [``LegacyWriter.Request, ``LegacyWriter.Reply,
        ``LegacyWriter.FinalRequest, ``LegacyWriter.FinalReply, ``LegacyWriter.ClearRequest,
        ``VerifySequencePool.respond]),
      (``CoreKeyHash.Writer.Service.images, [``Writer.writeImages, ``Writer.finalImages,
        ``Writer.clearImages]),
      (``CoreKeyHash.Writer.Paired, [``PairedIn, ``Writer.Service]),
      (``CoreKeyHash.Writer.Path.paired, [``paired_segment_closed, ``CoreSequence.gap,
        ``Writer.Service.even, ``Writer.Service.images]),
      (``CoreKeyHash.Writer.write, [``Writer.send, ``LegacyWriter.WriteThrough]),
      (``CoreKeyHash.Writer.finalize, [``LegacyWriter.FinalThrough, ``Writer.segment]),
      (``CoreKeyHash.Writer.clear, [``LegacyWriter.ClearPath, ``Writer.segment]),
      (``CoreKeyHash.Writer.compact, [``Writer.send, ``Writer.segment,
        ``LegacyWriter.CompactThrough]),
      (``CoreKeyHash.Writer.point, [``Writer.write, ``LegacyWriter.Modes.PairThrough]),
      (``CoreKeyHash.Writer.chosen, [``Writer.point, ``Writer.compact, ``Writer.write,
        ``Writer.segment]),
      (``CoreKeyHash.Writer.other, [``Writer.point, ``Writer.compact, ``Writer.finishRow,
        ``Writer.segment]),
      (``CoreKeyHash.Writer.inputRow, [``Writer.chosen, ``Writer.other]),
      (``CoreKeyHash.Writer.inputs, [``Writer.inputRow, ``LegacyWriter.Modes.Rows]),
      (``CoreKeyHash.Writer.version, [``Writer.send, ``LegacyWriter.AtVersion.path,
        ``KeyHash.AtHashChoice.path]),
      (``CoreKeyHash.Writer.Prefix.paired, [``Writer.version, ``Writer.compact,
        ``Writer.inputs, ``Writer.Path.paired, ``LegacyWriter.CountSite.path]),
      (``CoreKeyHash.Writer.start, [``KeyHash.OperandsThrough.extend,
        ``LegacyWriter.Modes.InputsThrough, ``Spend.PushSequence.bounds]),
      (``CoreKeyHash.Writer.Origin, [``Core.Legacy.caller, ``CoreKeyHash.HashSite,
        ``LegacyWriter.Modes.HashCaller, ``KeyHash.SelectedHash, ``KeyHash.localTest]),
      (``CoreKeyHash.Writer.ThroughInputs, [``Core.Legacy.caller,
        ``CoreKeyHash.ThroughHandler, ``Writer.Origin, ``Writer.Prefix, ``Writer.Paired]),
      (``CoreKeyHash.Writer.enter, [``CoreKeyHash.liftHandler, ``Writer.start,
        ``CoreKeyHash.hashSite, ``Writer.Prefix.paired, ``Writer.Origin.images]),
      (``CoreKeyHash.Writer.reachInputs, [``Writer.enter,
        ``LegacyWriter.Modes.reachInputs_of_weight]),
      (``CoreKeyHash.Writer.Prefix.witness, [``LegacyWriter.CompactThrough.witness,
        ``LegacyWriter.Modes.Rows.witness]),
      (``CoreKeyHash.Writer.ThroughInputs.witness, [``CoreKeyHash.ThroughHandler.witness,
        ``Writer.Prefix.witness, ``CoreKeyHash.Observed])] do
    let direct := (env.find? root).get!.getUsedConstantsAsSet
    for part in required do
      unless direct.contains part do throwError "{root} missing direct edge to {part}"
  let root := ``CoreKeyHash.Writer.reachInputs
  let used := ((visit env root).run {}).2
  for part in [``CoreKeyHash.positive, ``CoreKeyHash.builder, ``CoreKeyHash.deleted,
      ``CoreKeyHash.checkerCall, ``CoreKeyHash.transferKey, ``CoreKeyHash.transferSignature,
      ``Writer.version, ``Writer.compact, ``Writer.chosen, ``Writer.other, ``Writer.finishRow,
      ``Writer.send, ``Writer.Path.paired, ``Writer.Service.images, ``Core.Sha.extendFramed,
      ``paired_segment_closed, ``sailStep_agrees, ``LegacyWriter.reachCount_of_weight,
      ``LegacyWriter.Modes.writeInputs, ``KeyHash.reachSelected_of_weight] do
    unless used.contains part do throwError "{root} omits {part}"
  logInfo m!"{root} pairs every regular method through the effective input vector."
  let root := ``CoreKeyHash.Writer.ThroughInputs.witness
  let used := ((visit env root).run {}).2
  for part in [``Writer.Prefix.witness, ``CoreKeyHash.ThroughOperands.witness,
      ``LegacyWriter.reply_exists, ``LegacyWriter.Modes.Iteration.witness] do
    unless used.contains part do throwError "{root} omits {part}"
  logInfo m!"{root} instantiates the same caller and service choices."
