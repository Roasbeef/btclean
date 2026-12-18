import SailVerifyKeyHashWriterMessageWitness
import Lean

/-!
  # Pairing the output loop and both final words

  Checked claims:
  * The paired +740 writer includes the effective output vector.
  * A single admitted path connects its receiver to the original caller.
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
      (``CoreKeyHash.Writer.locking, [``Writer.write, ``Writer.segment,
        ``LegacyWriter.LockingThrough]),
      (``CoreKeyHash.Writer.original, [``Writer.write, ``Writer.compact, ``Writer.locking,
        ``Writer.segment, ``LegacyWriter.OutputStep]),
      (``CoreKeyHash.Writer.blank, [``Writer.write, ``Writer.compact, ``Writer.segment,
        ``LegacyWriter.Modes.BlankStep]),
      (``CoreKeyHash.Writer.outputRow, [``Writer.original, ``Writer.blank,
        ``LegacyWriter.Modes.OutputIteration]),
      (``CoreKeyHash.Writer.outputRows, [``Writer.outputRow, ``LegacyWriter.Modes.OutputRows]),
      (``CoreKeyHash.Writer.Outputs, [``LegacyWriter.Modes.Sending,
        ``LegacyWriter.Modes.OutputRows, ``LegacyWriter.CompactThrough,
        ``Core.Legacy.outputCount]),
      (``CoreKeyHash.Writer.Outputs.paired, [``Writer.outputRows, ``Writer.compact,
        ``Writer.segment, ``Writer.Path.paired]),
      (``CoreKeyHash.Writer.Outputs.witness, [``LegacyWriter.CompactThrough.witness,
        ``LegacyWriter.Modes.OutputRows.witness]),
      (``CoreKeyHash.Writer.Trailer, [``LegacyWriter.Modes.Sending,
        ``LegacyWriter.Modes.message, ``LegacyWriter.WriteThrough]),
      (``CoreKeyHash.Writer.Trailer.paired, [``Writer.Path.paired, ``Writer.write]),
      (``CoreKeyHash.Writer.Trailer.witness, [``LegacyWriter.WriteThrough.witness]),
      (``CoreKeyHash.Writer.ThroughMessage, [``Writer.ThroughInputs, ``Writer.Outputs,
        ``Writer.Trailer, ``Writer.Paired]),
      (``CoreKeyHash.Writer.enterMessage, [``Writer.enter, ``Writer.Outputs.paired,
        ``Writer.Trailer.paired, ``LegacyWriter.Modes.MessageThrough]),
      (``CoreKeyHash.Writer.reachMessage, [``Writer.enterMessage,
        ``LegacyWriter.Modes.reachMessage_of_weight]),
      (``CoreKeyHash.Writer.ThroughMessage.witness, [``Writer.ThroughInputs.witness,
        ``Writer.Outputs.witness, ``Writer.Trailer.witness])] do
    let direct := (env.find? root).get!.getUsedConstantsAsSet
    for part in required do
      unless direct.contains part do throwError "{root} missing direct edge to {part}"
  let root := ``CoreKeyHash.Writer.reachMessage
  let used := ((visit env root).run {}).2
  for part in [``Writer.chosen, ``Writer.other, ``Writer.original, ``Writer.blank,
      ``Writer.locking, ``Writer.Path.paired, ``Writer.Service.images,
      ``paired_segment_closed, ``LegacyWriter.Modes.AtOutput.original,
      ``LegacyWriter.Modes.AtOutput.substitute, ``LegacyWriter.Modes.Sending.lockTime,
      ``LegacyWriter.Modes.Sending.tag, ``LegacyWriter.Modes.reachOutputs_of_weight,
      ``BtcLean.Script.Sighash.legacyPreimage, ``KeyHash.reachSelected_of_weight] do
    unless used.contains part do throwError "{root} omits {part}"
  logInfo m!"{root} pairs both output paths and the full method before finalization."
  let root := ``CoreKeyHash.Writer.ThroughMessage.witness
  let used := ((visit env root).run {}).2
  for part in [``Writer.Prefix.witness, ``CoreKeyHash.ThroughOperands.witness,
      ``LegacyWriter.reply_exists, ``LegacyWriter.Modes.OutputIteration.witness] do
    unless used.contains part do throwError "{root} omits {part}"
  logInfo m!"{root} instantiates the same caller through the final trailer."
