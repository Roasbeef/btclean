import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireOutputScript

/-!
  # The RV64 deferred output script

  Checked claims:
  * The original row and script survive the nested 64-byte frame.
  * The argument stores omit the saved caller link at offset 64.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {baseMem : Memory}

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {prior payload : List UInt8} {n extent : Nat} {sp link dst : Word}

/-- The output length and capacity coincide in the measured argument
slots. The saved link leads back to the output helper. -/
def OutputVariableSlots (m : Memory) (src len : Word) : Prop :=
  readLE m (wireVariableSP + 0) 8 = btcdRV64WriteTxOutBufBase + 216 ∧
  readLE m (wireVariableSP + 72) 8 = writerPtr ∧
  readLE m (wireVariableSP + 80) 8 = hashPtr ∧
  readLE m (wireVariableSP + 96) 8 = src ∧
  readLE m (wireVariableSP + 104) 8 = len ∧
  readLE m (wireVariableSP + 112) 8 = len

/-- The reached writer saves the three exact script fields while leaving
the output link between its own 64-byte frame and its argument area. -/
theorem OutputScriptCall.saved (call : OutputScriptCall baseMem tx i h sig method ptr n prior s) :
    let out := variableSaved s.mem wireVariableSP s.regs
    OutputVariableSlots out (outputSource tx.body i n method)
      (word call.held.item.scriptPubKey.code.val.length) ∧
      readLE out wireOutputSP 8 = readLE s.mem wireOutputSP 8 := by
  have link : ∀ m : Memory, readLE m wireOutputSP 8 = readLE m (wireVariableSP + 64) 8 :=
    fun _ => rfl
  dsimp only [OutputVariableSlots, variableSaved]
  rw [link, link s.mem]
  simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, call.ret, call.writer.1,
    call.writer.2.1, call.script.1, call.script.2.1, call.script.2.2, and_self]

/-- The new 128-byte extent stops before all output spills. The saved
link at offset 64 survives separately within the occupied extent. -/
theorem OutputScriptCall.spill (call : OutputScriptCall baseMem tx i h sig method ptr n prior s)
    (mem : heap = variableSaved s.mem wireVariableSP s.regs) :
    OutputHeld baseMem tx i h sig method ptr n heap ∧ WireWriter heap prior ∧
      OutputSlots heap (TxCopy.outputRow n) ∧
      OutputVariableSlots heap (outputSource tx.body i n method)
        (word call.held.item.scriptPubKey.code.val.length) := by
  have frame : Framed s.mem heap wireVariableSP 128 := mem.symm ▸ variableSaved_frame _
  refine ⟨call.held.stack frame (by decide) (by decide)
    (frame _ _ (separate (by decide) (by decide) (by decide))),
    call.ready.stack frame (by decide) (by decide), ?_, mem.symm ▸ call.saved.1⟩
  have link : readLE heap wireOutputSP 8 = readLE s.mem wireOutputSP 8 := by
    rw [mem]; exact call.saved.2
  unfold OutputSlots
  unfold Framed at frame
  simp (disch := exact separate (by decide) (by decide) (by decide)) only
    [show wireOutputSP + 0 = wireOutputSP from BitVec.add_zero _, link, frame]
  exact call.output

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
