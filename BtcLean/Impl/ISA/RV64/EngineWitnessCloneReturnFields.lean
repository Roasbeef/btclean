import BtcLean.Impl.ISA.RV64.EngineWitnessCloneOutput
import BtcLean.Impl.ISA.RV64.ExecuteCloneDeliver
import BtcLean.Impl.ISA.RV64.ExecuteCloneDeliverExit

/-!
  # The transaction fields returned by the copy helper

  Checked claims:
  * Each register comes from its corresponding field in the local
    transaction, including the narrow version and lock time.
  * The transfer writes only the designated return slots.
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

private theorem half (m : Memory) (a : Word) :
    readLE m a 4 = ((readLE m a 8).truncate 32).zeroExtend 64 := by
  simp only [readLE]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases small : i < 32 <;> simp (disch := omega)

/-- These eight registers carry the result of the Go transaction copy. -/
def CloneRegisters (body : TxBody) (r : Nat → Word) : Prop :=
  r 10 = body.version.toBitVec.signExtend 64 ∧ r 11 = TxCopy.inputTable ∧
  r 12 = word body.inputs.val.length ∧ r 13 = word body.inputs.val.length ∧
  r 14 = CloneArray.outPtrs.address body.outputs.val.length ∧
  r 15 = word body.outputs.val.length ∧ r 16 = word body.outputs.val.length ∧
  r 17 = body.lockTime.toBitVec.zeroExtend 64

/-- The copy writes exactly eight words within the return area. -/
theorem cloneReturn_frame :
    Framed m (copyVerifier m (cloneSP + 136) (cloneSP + 72) 8) (cloneSP + 72) 64 :=
  copyVerifier_span _ _ _ 8 8 le_rfl (by decide)

/-- The eight return slots encode the local transaction, including
the same two pointer tables, element counts and capacities. -/
theorem CloneLocal.returned (fields : CloneLocal body m)
    (copied : heap = copyVerifier m (cloneSP + 136) (cloneSP + 72) 8) :
    readLE heap (cloneSP + 72) 4 = body.version.toBitVec.zeroExtend 64 ∧
    readLE heap (cloneSP + 80) 8 = TxCopy.inputTable ∧
    readLE heap (cloneSP + 88) 8 = word body.inputs.val.length ∧
    readLE heap (cloneSP + 96) 8 = word body.inputs.val.length ∧
    readLE heap (cloneSP + 104) 8 = CloneArray.outPtrs.address body.outputs.val.length ∧
    readLE heap (cloneSP + 112) 8 = word body.outputs.val.length ∧
    readLE heap (cloneSP + 120) 8 = word body.outputs.val.length ∧
    readLE heap (cloneSP + 128) 4 = body.lockTime.toBitVec.zeroExtend 64 := by
  have gap : DisjointRead (cloneSP + 72) 64 (cloneSP + 136) 64 :=
    separate (by decide) (by decide) (by decide)
  rw [copied]
  have slots := copyVerifier_slot m 8 (by decide) gap
  refine ⟨?_, (slots 1 (by decide)).trans fields.inputs, (slots 2 (by decide)).trans fields.count,
    (slots 3 (by decide)).trans fields.capacity, (slots 4 (by decide)).trans fields.outputs,
    (slots 5 (by decide)).trans fields.length, (slots 6 (by decide)).trans fields.room, ?_⟩
  · refine Eq.trans ?_ fields.version
    rw [half, half m]
    exact congrArg (fun x : Word => (x.truncate 32).zeroExtend 64) (slots 0 (by decide))
  refine Eq.trans ?_ fields.lock
  rw [half, half m]
  exact congrArg (fun x : Word => (x.truncate 32).zeroExtend 64) (slots 7 (by decide))

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
