import BtcLean.Impl.ISA.X86.EngineWitnessSigningMode
import BtcLean.Impl.ISA.X86.ExecuteSigningBlankStep

/-!
  # The blank output fields

  Checked claims:
  * Both loads and every write use the granted storage. The new
    record contains the reference blank value and the copied inputs survive.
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

open BtcLean.Script.Sighash

variable {dst : Word} {len seq : Nat}

/-- The amount is all ones and the script header is nil after
executing the stores for a blank output. -/
theorem blankRow_fields : TxRecord.OutputAt (blankRow m dst) dst 0 blankOutput := by
  constructor
  · conv => lhs; arg 2; rw [← BitVec.add_zero dst]
    simp (disch := decide) only [blankRow, DisjointRead.read_field]
    rw [BitVec.add_zero, Scan.read_eight]
    rfl
  simp (disch := decide) only [TxRecord.ScriptAt, blankRow, BitVec.add_assoc, BitVec.reduceAdd,
    DisjointRead.read_field, Scan.read_eight]
  exact ⟨trivial, Scan.read_eight _ _ _, Scan.read_eight _ _ _⟩

/-- Both pointer loads fit their table slot. The entire target
row is writable and misses that slot. -/
theorem blankAccess (space : TxCopy.Buffers permissions body)
    (lt : n < body.outputs.val.length) :
    UserSpan space.outputs.grant.readable (TxCopy.outputTable + word (8 * n)) 8 ∧
    UserSpan space.outputs.grant.writable (TxCopy.outputRow n) 32 ∧
    DisjointRead (TxCopy.outputRow n) 32 (TxCopy.outputTable + word (8 * n)) 8 := by
  have small := lt.trans_le space.bounds.outputs
  obtain ⟨_, slot⟩ := CloneOutput.fresh small
  refine ⟨CloneArray.user ?_ slot.2, (CloneOutput.access space lt).2, ?_⟩
  · exact (space.outputPointers.read.field _ _ (by omega)).mono
      (fun x h => space.outputs.prior.2.1 x (space.inputs.prior.2.1 x h))
  have addr := TxCopy.outputRow_toNat small
  have src : (TxCopy.outputTable + word (8 * n)).toNat = 0x4200000 + 8 * n := by
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    change (0x4200000 + _ % _) % _ = _
    omega
  apply RV64.EngineWitness.separate <;> omega

/-- A blank written inside the output allocation preserves every
input and advances the measured blank prefix by exactly one row. -/
theorem SigningData.blank (data : SigningData body i ptr len body.inputs.val.length seq n m)
    (lt : n < body.outputs.val.length) :
    SigningData body i ptr len body.inputs.val.length seq (n + 1)
      (blankRow m (TxCopy.outputRow n)) := by
  have limit := data.inputs.count
  have addr := TxCopy.outputRow_toNat (lt.trans_le data.outputs.count)
  have ptrTable : TxCopy.inputTable.toNat = 0x4100000 := rfl
  have recordTable : TxCopy.inputRows.toNat = 0x4300000 := rfl
  refine ⟨data.inputs.after blankRow_frame ?_ ?_,
    data.outputs.next lt blankRow_frame blankRow_fields⟩
  all_goals apply RV64.EngineWitness.separate <;> omega

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
