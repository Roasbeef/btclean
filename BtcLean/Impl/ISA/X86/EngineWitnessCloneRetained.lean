import BtcLean.Impl.ISA.X86.EngineWitnessCloneOutputs
import BtcLean.Impl.ISA.Spend.TxCopyScripts

/-!
  # Keeping all inputs across the final allocation

  Checked claims:
  * The live header and the complete input vector survive the last
    typed grant, before any change to the fields used for signing.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {w : State} {space : TxCopy.Buffers permissions body}

/-- The fourth call touches only the final count and link within this interval. -/
theorem CloneOutputs.frame (reply : CloneOutputs body space scratch z u v) :
    Framed z.mem u.mem cloneSP 40 := by
  rw [reply.mem]
  exact cloneOutputs_frame _ _

/-- The checked request and typed response leave the caller's words in place. -/
theorem CloneOutputs.kept (reply : CloneOutputs body space scratch z u v) :
    CloneFrame z.mem v.mem := by
  refine CloneFrame.trans (CloneFrame.stack ?_) reply.rows.kept
  intro x k gap
  exact reply.frame _ _ (by simpa using gap.storeField 0 40 (by decide))

/-- The fourth grant leaves both live table addresses and lengths in place. -/
theorem CloneOutputs.fields (reply : CloneOutputs body space scratch z u v)
    (fields : CloneLocal body z.mem) : CloneLocal body v.mem := by
  apply reply.rows.localFields
  rw [reply.mem]
  have put (h : Memory) (val : Word) :
      storeLE 8 h cloneSP val = storeLE 8 h (cloneSP + 0) val := rfl
  rw [put]
  exact (fields.save (by decide) (by decide)).save (by decide) (by decide)

/-- Both input allocations end below the new output storage, so
every slot and every copied input byte still has its original value. -/
theorem CloneOutputs.prefix (reply : CloneOutputs body space scratch z u v)
    (done : CloneInput body i a b body.inputs.val.length z) :
    TxCopy.Prefix a.mem (TxFixture.inputPtr i) TxCopy.inputTable TxCopy.inputRows 96
      body.inputs.val.length v.mem := by
  have small := space.bounds.inputs
  have table : TxCopy.inputTable.toNat + 8 * body.inputs.val.length ≤
      CloneArray.outputs.base.toNat := by change 0x4100000 + _ ≤ 0x4600000; omega
  have records : TxCopy.inputRows.toNat + 96 * body.inputs.val.length ≤
      CloneArray.outputs.base.toNat := by change 0x4300000 + _ ≤ 0x4600000; omega
  have frame := reply.frame
  have before := done.done.after frame
    (separate (by decide) (table.trans (by decide)) (.inl (by decide)))
    (separate (by decide) (records.trans (by decide)) (.inl (by decide)))
  have pointers := bufferCaller (sp := cloneSP) (ptr := CloneArray.outputs.base)
    (by decide) (by decide) table
  have rows := bufferCaller (sp := cloneSP) (ptr := CloneArray.outputs.base)
    (by decide) (by decide) records
  have keep := reply.rows.caller.2.2.2.2.2.2.2
  intro j hj
  obtain ⟨slot, bytes⟩ := before j hj
  refine ⟨(keep.read (pointers.field (8 * j) 8 (by omega))).trans slot, ?_⟩
  intro k hk
  exact (keep _ ((rows.field (96 * j) 96 (by omega)).2 k hk)).trans (bytes k hk)

/-- The untouched input vector has its original fields before
the first script or sequence update. -/
theorem CloneOutputs.beginSigning (entry : CloneAt body i method ptr code t a)
    (done : CloneInput body i a b body.inputs.val.length z)
    (reply : CloneOutputs body entry.space scratch z u v) :
    TxCopy.InputPass v.mem body i ptr code.length 0 0 :=
  (reply.prefix done).beginInputs entry.tx ptr code.length

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
