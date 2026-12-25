import BtcLean.Impl.ISA.Core.Bip341.Operands
import BtcLean.Impl.ISA.Core.LegacyObject

/-!
  # The BIP341 view of a transaction object

  The legacy hash needs every record of the transaction. The BIP341 hash
  needs the record of the signed input and the output with the same index.

  Checked claims:
  * An object with all records and aligned vectors has what the BIP341 hash
    reads, for every input.
-/

namespace BtcLean.Impl.ISA.Core.Legacy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {ok : Word → Prop} {z : Word × Nat} {sp tx : Word} {m : Memory} {body : TxBody} {i : Nat}
  {input : TxIn}

/-- The object with aligned vectors has the BIP341 operands of input `i`. -/
theorem Object.taproot (h : Object ok z sp m tx body) (even : tx.toNat % 8 = 0)
    (inputs : (readLE m tx 8).toNat % 8 = 0) (outputs : (readLE m (tx + 24#64) 8).toNat % 8 = 0)
    (get : body.inputs.val[i]? = some input) :
    Bip341.Operands ok z sp m tx (readLE m tx 8 + word (104 * i)) i body input := by
  have row := h.input i input get
  obtain ⟨lt, -⟩ := List.getElem?_eq_some_iff.mp get
  have most := h.inputCount
  exact {
    header := h.header
    even := even
    version := h.version
    lockTime := h.lockTime
    rows := rfl
    inputGap := h.inputGap
    inputCount := h.inputCount
    outputGap := h.outputGap
    outputCount := h.outputCount
    signed := get
    record := row.record
    rowEven := by
      rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    txid := row.txid
    vout := row.vout
    sequence := row.sequence
    output := fun out at_ => by
      obtain ⟨data, record⟩ := h.output i out at_
      exact ⟨_, data, rfl, by rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]; omega, record⟩ }

end BtcLean.Impl.ISA.Core.Legacy
