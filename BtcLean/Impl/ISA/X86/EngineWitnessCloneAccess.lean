import BtcLean.Impl.ISA.X86.EngineWitnessCloneSource

/-!
  # The two destination accesses at each input index

  Checked claims:
  * Only the three current grants are needed for both the pointer
    store and the six vector moves at any in-range index.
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
theorem CloneInput.fresh (small : n < 2 ^ 15) :
    CloneSpan (TxCopy.inputRows + word (96 * n)) 96 ∧
    CloneSpan (TxCopy.inputTable + word (8 * n)) 8 :=
  ⟨(show CloneSpan TxCopy.inputRows (96 * 2 ^ 15) by unfold CloneSpan; decide).field
      (by omega) (by decide),
    (show CloneSpan TxCopy.inputTable (8 * 2 ^ 15) by unfold CloneSpan; decide).field
      (by omega) (by decide)⟩

/-- Every original access remains valid under the three ordered grants. -/
theorem CloneInput.prior (space : TxCopy.Buffers permissions body) :
    permissions.Within space.inputs.grant := by
  obtain ⟨ex, read, write⟩ := space.inputPointers.prior
  obtain ⟨ex', read', write'⟩ := space.outputPointers.prior
  obtain ⟨ex'', read'', write''⟩ := space.inputs.prior
  exact ⟨fun x h => ex'' x (ex' x (ex x h)), fun x h => read'' x (read' x (read x h)),
    fun x h => write'' x (write' x (write x h))⟩

/-- Both indexed stores are writable after the input row grant. -/
theorem CloneInput.access (space : TxCopy.Buffers permissions body)
    (lt : n < body.inputs.val.length) :
    UserSpan space.inputs.grant.writable (TxCopy.inputTable + word (8 * n)) 8 ∧
    UserSpan space.inputs.grant.writable (TxCopy.inputRows + word (96 * n)) 96 := by
  obtain ⟨row, slot⟩ := fresh (lt.trans_le space.bounds.inputs)
  refine ⟨CloneArray.user ?_ slot.2, CloneArray.user ?_ row.2⟩
  · exact (space.inputPointers.write.field _ _ (by omega)).mono
      (fun x h => space.inputs.prior.2.2 x (space.outputPointers.prior.2.2 x h))
  exact space.inputs.write.field _ _ (by omega)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
