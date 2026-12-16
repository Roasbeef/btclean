import BtcLean.Impl.ISA.RV64.ExecuteSigningBlankStep
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningState

/-!
  # The granted output row after all four stores

  Checked claims:
  * The four words encode the blank output used by SINGLE.
  * The pointer slot and both copied input arrays survive each blank.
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

open BtcLean.Script.Sighash

variable {dst : Word} {len seq n : Nat}

/-- The all-ones amount and the three zero words give the blank output. -/
theorem blankRow_fields : TxRecord.OutputAt (blankRow m dst) dst 0 blankOutput := by
  constructor
  · conv => lhs; arg 2; rw [← BitVec.add_zero dst]
    simp (disch := decide) only [blankRow, DisjointRead.read_field]
    rw [BitVec.add_zero, Scan.read_eight]
    rfl
  simp (disch := decide) only [TxRecord.ScriptAt, blankRow, BitVec.add_assoc, BitVec.reduceAdd,
    DisjointRead.read_field, Scan.read_eight]
  exact ⟨trivial, Scan.read_eight _ _ _, Scan.read_eight _ _ _⟩

/-- Both pointer reads fit the same table slot outside the writable output row. -/
theorem blankAccess (space : TxCopy.Buffers permissions body)
    (lt : n < body.outputs.val.length) :
    DataAccess space.outputs.grant.readable (TxCopy.outputTable + word (8 * n)) 8 ∧
    Span space.outputs.grant.writable (TxCopy.outputRow n) 32 ∧
    DisjointRead (TxCopy.outputRow n) 32 (TxCopy.outputTable + word (8 * n)) 8 := by
  have small := lt.trans_le space.bounds.outputs
  refine ⟨⟨(CloneOutput.fresh small).2.2.2, ?_⟩, space.outputs.write.field _ _ (by omega), ?_⟩
  · exact (space.outputPointers.read.field _ _ (by omega)).mono
      (fun x h => space.outputs.prior.2.1 x (space.inputs.prior.2.1 x h))
  have addr := TxCopy.outputRow_toNat small
  have src : (TxCopy.outputTable + word (8 * n)).toNat = 0x4200000 + 8 * n := by
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    change (0x4200000 + _ % _) % _ = _
    omega
  apply separate <;> omega

/-- A blank advances the output prefix and preserves the earlier input edits. -/
theorem SigningData.blank (data : SigningData body i ptr len body.inputs.val.length seq n m)
    (lt : n < body.outputs.val.length) :
    SigningData body i ptr len body.inputs.val.length seq (n + 1)
      (blankRow m (TxCopy.outputRow n)) := by
  have limit := data.1.count
  have addr := TxCopy.outputRow_toNat (lt.trans_le data.2.count)
  have ptrTable : TxCopy.inputTable.toNat = 0x4100000 := rfl
  have recordTable : TxCopy.inputRows.toNat = 0x4300000 := rfl
  refine ⟨data.1.after blankRow_frame ?_ ?_, data.2.next lt blankRow_frame blankRow_fields⟩
  all_goals apply separate <;> omega

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
