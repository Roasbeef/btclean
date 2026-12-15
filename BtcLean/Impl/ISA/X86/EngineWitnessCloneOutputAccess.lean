import BtcLean.Impl.ISA.X86.EngineWitnessCloneOutputSource

/-!
  # Output slot and row permissions

  Checked claims:
  * The four measured grants provide both destination accesses.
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

/-- An in-bounds pointer entry and row occupy separate parts of user memory. -/
theorem CloneOutput.fresh (small : n < 2 ^ 17) :
    CloneSpan (TxCopy.outputRows + word (32 * n)) 32 ∧
    CloneSpan (TxCopy.outputTable + word (8 * n)) 8 :=
  ⟨(show CloneSpan TxCopy.outputRows (32 * 2 ^ 17) by unfold CloneSpan; decide).field
      (by omega) (by decide),
    (show CloneSpan TxCopy.outputTable (8 * 2 ^ 17) by unfold CloneSpan; decide).field
      (by omega) (by decide)⟩

/-- Every original access remains valid under the four ordered grants. -/
theorem CloneOutput.prior (space : TxCopy.Buffers permissions body) :
    permissions.Within space.outputs.grant := by
  have prior := CloneInput.prior space
  exact ⟨fun x h => space.outputs.prior.1 x (prior.1 x h),
    fun x h => space.outputs.prior.2.1 x (prior.2.1 x h),
    fun x h => space.outputs.prior.2.2 x (prior.2.2 x h)⟩

/-- Both indexed stores are writable after the output row grant. -/
theorem CloneOutput.access (space : TxCopy.Buffers permissions body)
    (lt : n < body.outputs.val.length) :
    UserSpan space.outputs.grant.writable (TxCopy.outputTable + word (8 * n)) 8 ∧
    UserSpan space.outputs.grant.writable (TxCopy.outputRows + word (32 * n)) 32 := by
  obtain ⟨row, slot⟩ := fresh (lt.trans_le space.bounds.outputs)
  refine ⟨CloneArray.user ?_ slot.2, CloneArray.user ?_ row.2⟩
  · exact (space.outputPointers.write.field _ _ (by omega)).mono
      (fun x h => space.outputs.prior.2.2 x (space.inputs.prior.2.2 x h))
  exact space.outputs.write.field _ _ (by omega)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
