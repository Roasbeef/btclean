import BtcLean.Impl.ISA.X86.EngineWitnessCloneOutputProgress
import BtcLean.Impl.ISA.X86.ExecuteCloneRet

/-!
  # Readback of the copied transaction result

  Checked claims:
  * All eight fields, including both four-byte scalar ends,
    reach the temporary from their matching local words.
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

/-- The eight meaningful fields of the temporary agree with
the local transaction and with its typed buffer sizes. -/
def CloneResult (body : TxBody) (m : Memory) : Prop :=
  (readLE m (cloneSP + 72) 4).truncate 32 = body.version.toBitVec ∧
  readLE m (cloneSP + 80) 8 = TxCopy.inputTable ∧
  readLE m (cloneSP + 88) 8 = word body.inputs.val.length ∧
  readLE m (cloneSP + 96) 8 = word body.inputs.val.length ∧
  readLE m (cloneSP + 104) 8 = CloneArray.outPtrs.address body.outputs.val.length ∧
  readLE m (cloneSP + 112) 8 = word body.outputs.val.length ∧
  readLE m (cloneSP + 120) 8 = word body.outputs.val.length ∧
  (readLE m (cloneSP + 128) 4).truncate 32 = body.lockTime.toBitVec

private theorem lowWord (h : Memory) (x : Word) :
    (readLE h x 4).truncate 32 = (readLE h x 8).truncate 32 := by
  simp only [readLE]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp (disch := omega)

/-- The four pairs of transferred words reproduce each field
even when the unused halves of the outer words are arbitrary. -/
theorem CloneLocal.result (fields : CloneLocal body m) :
    CloneResult body (copyFields m (cloneSP + 136) (cloneSP + 72) 8) := by
  have get := copyFields_slot m (cloneSP + 136) (cloneSP + 72) 8 (by decide)
  refine ⟨?_, (get 1 (by decide)).trans fields.inputs, (get 2 (by decide)).trans fields.count,
    (get 3 (by decide)).trans fields.capacity, (get 4 (by decide)).trans fields.outputs,
    (get 5 (by decide)).trans fields.length, (get 6 (by decide)).trans fields.room, ?_⟩
  · refine Eq.trans ?_ fields.version
    rw [lowWord, lowWord m]
    exact congrArg (fun x : Word => x.truncate 32) (get 0 (by decide))
  refine Eq.trans ?_ fields.lock
  rw [lowWord, lowWord m]
  exact congrArg (fun x : Word => x.truncate 32) (get 7 (by decide))

/-- The result copy changes only the 64 bytes below the local header. -/
theorem cloneResult_frame (m : Memory) :
    Framed m (copyFields m (cloneSP + 136) (cloneSP + 72) 8) (cloneSP + 72) 64 :=
  copyFields_span _ _ _ _ 8 le_rfl (by decide)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
