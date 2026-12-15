import BtcLean.Impl.ISA.RV64.EngineWitnessSigningCursor
import BtcLean.Impl.ISA.RV64.ExecuteSigningOmitRow

/-!
  # An input script edit inside the copied transaction

  Checked claims:
  * The pointer cell can be read and the row can be written using
    only the rights of the four earlier typed responses.
  * Each replacement is confined to one 24-byte script header.
  * The saved header or three zeros advance the measured script pass.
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

variable {n len k : Nat}

/-- For an in-bounds index, actual grants suffice to read its pointer
and write the pointed-to row. -/
theorem signingAccess (space : TxCopy.Buffers permissions body) (lt : n < body.inputs.val.length) :
    DataAccess space.outputs.grant.readable (TxCopy.inputTable + word (8 * n)) 8 ∧
    Span space.outputs.grant.writable (TxCopy.row n) 96 := by
  refine ⟨⟨(CloneInput.fresh (lt.trans_le space.bounds.inputs)).2.2.2, ?_⟩, ?_⟩
  · exact (space.inputPointers.read.field _ _ (by omega)).mono
      (fun a h => space.outputs.prior.2.1 a
        (space.inputs.prior.2.1 a (space.outputPointers.prior.2.1 a h)))
  exact (space.inputs.write.field _ _ (by omega)).mono space.outputs.prior.2.2

/-- The machine writes the selected header or the empty slice if
this index differs from the chosen input. -/
def scriptEdit (m : Memory) (n i : Nat) (ptr : Word) (len : Nat) : Memory :=
  signingWrite m (TxCopy.row n) (if n = i then ptr else 0) (if n = i then word len else 0)
    (if n = i then 25 else 0)

/-- The three stores use only bytes 40 through 63 of this row. -/
theorem scriptEdit_frame :
    Framed m (scriptEdit m n i ptr len) (TxCopy.row n + 40) 24 := by
  intro x w gap
  unfold scriptEdit signingWrite
  have first := gap.storeField 0 8 (by decide)
  have next := gap.storeField 8 8 (by decide)
  have last := gap.storeField 16 8 (by decide)
  rw [BitVec.add_zero] at first
  rw [BitVec.add_assoc] at next last
  erw [first.read_store, last.read_store, next.read_store]

/-- The stored lengths and pointer exactly match the selected script
at the chosen position and are all zero elsewhere. -/
theorem scriptEdit_header :
    TxCopy.SigningHeader (scriptEdit m n i ptr len) n i ptr len := by
  unfold scriptEdit signingWrite TxCopy.SigningHeader
  simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, and_self]

/-- A completed script edit retains the output copies and advances
the input invariant by a single position. -/
theorem SigningData.edit (data : SigningData body i ptr len n 0 0 m)
    (lt : n < body.inputs.val.length) :
    SigningData body i ptr len (n + 1) 0 0 (scriptEdit m n i ptr len) := by
  have small := lt.trans_le data.1.count
  have bound := data.2.count
  have row : (TxCopy.row n).toNat = 0x4300000 + 96 * n := by
    rw [TxCopy.row, BitVec.toNat_add, word, BitVec.toNat_ofNat]
    change (0x4300000 + _) % _ = _
    omega
  have lo : (TxCopy.row n + 40).toNat = 0x4300000 + 96 * n + 40 := by
    rw [BitVec.toNat_add, row]
    change (_ + 40) % _ = _
    omega
  refine ⟨data.1.setScript lt scriptEdit_frame scriptEdit_header,
    data.2.after scriptEdit_frame ?_ ?_⟩
  · have x : TxCopy.outputTable.toNat = 0x4200000 := rfl
    apply separate <;> omega
  have x : TxCopy.outputRows.toNat = 0x4600000 := rfl
  apply separate <;> omega

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
