import BtcLean.Impl.ISA.X86.VerifySavedPairMethodInputs
import BtcLean.Impl.ISA.X86.VerifyUnlockModeDigestReturn

/-!
  # The complete flagged signing preimage

  Use the existing regular serializer for both vectors and the trailer.
  The input count and first version reply belong to the original
  flagged invocation. Each later service receives its prescribed
  scratch choice.

  Checked claims:
  * Every selected row, lock time and method byte reaches the same writer.
  * The actual receiver holds the complete independent preimage at +1045.
  * The original caller and flag spill are unchanged through the final write.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word DisjointRead readLE)
open BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address : Word} {method : UInt8}
  {flags : Script.Flags} {origin target u t d ctor back call s start counted message : State}
  {tx : Tx} {i : Nat} {coin : Coin}
  {w : LegacyScratch} {size : hash.length = 20}

/-- A complete serializer execution from the selected signing
call to its first Finalize setup, with a single set of replies. -/
structure MethodMessage (flags : Script.Flags) (tx : Tx) (i : Nat) (coin : Coin)
    (hash signature key : List UInt8) (ptr address : Word) (method : UInt8)
    (size : hash.length = 20) (w : LegacyScratch)
    (origin target u t d ctor back call s message : State) : Prop where
  /-- The version came from this invocation's original transaction. -/
  version : MethodWritten flags tx i coin hash signature key ptr address method
    origin target u t d ctor back call w.version s
  /-- Each writer starts at the preceding writer's exact return. -/
  path : ∃ start counted inputs ready outputs,
    ModeCountWritten method tx i hash signature s start counted (w.inputCount 0) (w.inputCount 1) ∧
    ModeInputsWritten method tx.body i coin hash signature size w.modeInputs counted inputs ∧
    ModeOutputCount method tx.body i coin hash signature size inputs ready
      (w.outputCount 0) (w.outputCount 1) ∧
    ModeOutputsWritten method tx.body i coin hash signature size w.outputs ready outputs ∧
    ModeTrailerWritten method tx.body i coin hash signature size outputs message
      w.lockTime w.method

/-- Every regular method processes all selected input and output rows,
then writes the lock time and full method through the same receiver. -/
theorem MethodWritten.serialize
    (version : MethodWritten flags tx i coin hash signature key ptr address method
      origin target u t d ctor back call w.version s)
    (count : ModeCountWritten method tx i hash signature s start counted
      (w.inputCount 0) (w.inputCount 1))
    (src : InputSource tx.body i coin hash signature counted.mem)
    (size : hash.length = 20) (bound : signature.length ≤ 520)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    ∃ message, MethodMessage flags tx i coin hash signature key ptr address method size w
      origin target u t d ctor back call s message := by
  obtain ⟨inputs, rows⟩ := version.writeInputs count src size w.modeInputs
  have outputData := version.outputSource rows count bound
  obtain ⟨ready, wrote⟩ :=
    rows.writeOutputCount outputData regular (w.outputCount 0) (w.outputCount 1)
  obtain ⟨outputs, all⟩ := wrote.writeOutputs regular w.outputs
  obtain ⟨message, tail⟩ := all.trailer regular w.lockTime w.method
  exact ⟨message, version, start, counted, inputs, ready, outputs, count, rows, wrote, all, tail⟩

/-- At the first Finalize setup the actual SHA receiver contains
the complete independent preimage for the selected transaction. -/
theorem MethodMessage.preimage
    (h : MethodMessage flags tx i coin hash signature key ptr address method size w
      origin target u t d ctor back call s message) :
    message.pc = coreAMD64SignatureHashBase + 1045 ∧
      Core.Sha.Buffered message.mem writerContext
        (Script.Sighash.legacyPreimage (Spend.keyHashCode hash signature) tx.body i
          method.toUInt32) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, tail⟩ := h.path
  exact ⟨tail.pc, tail.stream⟩

/-- The input, output and trailer replies stay below the caller's
checker fields and the guard above the writer. -/
theorem MethodMessage.frame
    (h : MethodMessage flags tx i coin hash signature key ptr address method size w
      origin target u t d ctor back call s message) :
    SerializerFrame d.mem message.mem := by
  obtain ⟨_, _, _, _, _, count, inputs, outputCount, outputs, tail⟩ := h.path
  intro a n gap
  have outer : DisjointRead (scratchAt compactLink) 4896 a n :=
    gap.storeField 48 4896 (by decide)
  have prior : DisjointRead (scratchAt writerLink) 4832 a n :=
    gap.storeField 112 4832 (by decide)
  exact (tail.frame.span _ _ outer).trans ((outputs.frame _ _ gap).trans
    ((outputCount.frame.span _ _ gap).trans ((inputs.frame _ _ outer).trans
      ((count.frame _ _ outer).trans (h.version.frame _ _ prior)))))

/-- The selected caller and the saved consensus word survive all
serializer writes, including nested output-count calls. -/
theorem MethodMessage.caller
    (h : MethodMessage flags tx i coin hash signature key ptr address method size w
      origin target u t d ctor back call s message)
    (good : Spend.HasKeyShape key) :
    CheckCaller flags signature key origin message.mem ∧
      readLE message.mem (checkerSP + 184) 8 = Eval.Consensus.argument flags := by
  have changes : DigestChanges d.mem message.mem := fun a n low _ => h.frame a n low
  obtain ⟨caller, saved, _⟩ := h.version.decision.caller changes good
  exact ⟨caller, saved⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
