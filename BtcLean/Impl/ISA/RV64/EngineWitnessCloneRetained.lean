import BtcLean.Impl.ISA.RV64.EngineWitnessCloneOutputs
import BtcLean.Impl.ISA.Spend.TxCopyScripts

/-!
  # Input copies retained across output allocation

  Checked claims:
  * Every already-published slot and every input row survives the response.
  * Both header and original signing context survive.
  * A completed input prefix supplies the initial script and sequence passes.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

variable {space : TxCopy.Buffers permissions body} {z : State}

/-- The output-array request and reply keep the source and signing frame. -/
theorem CloneOutputs.kept (reply : CloneOutputs body space scratch z a b) :
    CloneFrame z.mem b.mem := by
  refine CloneFrame.trans ?_ reply.rows.kept
  rw [reply.mem]
  exact CloneFrame.stack (Framed.write (by decide) (fun _ _ _ => rfl))
    (DisjointRead.read_store (separate (by decide) (by decide) (by decide)) _ _)

/-- The output pointer and its two counts remain those of the local header. -/
theorem CloneOutputs.fields (reply : CloneOutputs body space scratch z a b)
    (header : CloneLocal body z.mem) : CloneLocal body b.mem := by
  have loaded : CloneLocal body a.mem := by
    rw [reply.mem]
    exact header.save (by decide) (by decide)
  exact reply.rows.localFields loaded

/-- Every copied input byte and each published pointer lies below the
new output storage, regardless of the output count. -/
theorem CloneOutputs.prefix (reply : CloneOutputs body space scratch z a b)
    {offset : Nat} (done : CloneInput body i m body.inputs.val.length z offset) :
    TxCopy.Prefix m (TxFixture.inputPtr i) TxCopy.inputTable TxCopy.inputRows 96
      body.inputs.val.length b.mem := by
  have small := space.bounds.inputs
  have table : TxCopy.inputTable.toNat + 8 * body.inputs.val.length ≤
      CloneArray.outputs.base.toNat := by change 0x4100000 + _ ≤ 0x4600000; omega
  have records : TxCopy.inputRows.toNat + 96 * body.inputs.val.length ≤
      CloneArray.outputs.base.toNat := by change 0x4300000 + _ ≤ 0x4600000; omega
  have frame : Framed z.mem a.mem (cloneSP + 32) 8 := by
    rw [reply.mem]
    exact fun _ _ gap => gap.read_store ..
  have before := done.done.after frame
    (separate (by decide) (table.trans (by decide)) (.inl (by decide)))
    (separate (by decide) (records.trans (by decide)) (.inl (by decide)))
  have pointers := bufferCaller (sp := cloneSP) (buf := CloneArray.outputs.base)
    (by decide) (by decide) table
  have rows := bufferCaller (sp := cloneSP) (buf := CloneArray.outputs.base)
    (by decide) (by decide) records
  have keep := reply.rows.caller.2.2.2
  intro j hj
  obtain ⟨slot, bytes⟩ := before j hj
  refine ⟨(keep.read (pointers.field (8 * j) 8 (by omega))).trans slot, ?_⟩
  intro k hk
  exact (keep _ ((rows.field (96 * j) 96 (by omega)).2 k hk)).trans (bytes k hk)

/-- A full prefix before the last allocation still has its exact original
outpoints and sequences, in order, before either signing pass. -/
theorem CloneOutputs.beginSigning (entry : CloneAt body i method ptr code t c)
    {offset : Nat} (done : CloneInput body i c.mem body.inputs.val.length z offset)
    (reply : CloneOutputs body entry.space scratch z a b) :
    TxCopy.InputPass b.mem body i ptr code.length 0 0 :=
  (reply.prefix done).beginInputs entry.tx ptr code.length

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
