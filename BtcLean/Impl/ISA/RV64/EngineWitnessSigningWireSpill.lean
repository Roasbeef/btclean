import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireVariable

/-!
  # The RV64 script call preserves the outer input

  Checked claims:
  * The helper stores fit below the original input slots.
  * The two frame gaps preserve both caller links.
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

/-- The new 128-byte extent stops before all input spills. The saved
link at offset 64 survives separately within the occupied extent. -/
theorem ScriptInvocation.spill (call : ScriptInvocation baseMem tx i h sig method ptr n prior s)
    (mem : heap = variableSaved s.mem wireVariableSP s.regs) :
    InputHeld baseMem tx i h sig method ptr n heap ∧ WireWriter heap prior ∧
      WireInputSlots heap (TxCopy.row (TxCopy.position i n method.toUInt32)) ∧
      VariableSlots heap (wireScriptAddress i n method ptr)
        (word call.held.item.scriptSig.code.val.length) (wireScriptCapacity i n method) := by
  have frame : Framed s.mem heap wireVariableSP 128 := mem.symm ▸ variableSaved_frame _
  refine ⟨call.held.stack frame (by decide) (by decide)
    (frame _ _ (separate (by decide) (by decide) (by decide))),
    call.ready.stack frame (by decide) (by decide), ?_, mem.symm ▸ call.saved.1⟩
  have link : readLE heap wireInputSP 8 = readLE s.mem wireInputSP 8 := by
    rw [mem]; exact call.saved.2
  unfold WireInputSlots
  unfold Framed at frame
  simp (disch := exact separate (by decide) (by decide) (by decide)) only
    [show wireInputSP + 0 = wireInputSP from BitVec.add_zero _, link, frame]
  exact call.input

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
