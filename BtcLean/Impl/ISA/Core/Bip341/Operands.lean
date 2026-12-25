import BtcLean.Impl.ISA.Core.Bip143.OutputRow

/-!
  # The transaction in a call of Core's Taproot signature hash

  The routine reads the header, the record of the signed input and, for
  SINGLE, the output with the same index. The layout is the same on both
  machines. All of these objects lie outside the routine's stack block.

  Checked claims:
  * The transaction survives every write in the stack block.
  * The code computes the distance of an output record from its index.
-/

namespace BtcLean.Impl.ISA.Core.Bip341

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.StackBlock
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize
open Bip143 (OutputRow)
open ShaReply (argument)

/-- The caller's transaction as the routine reads it. The record of the
signed input is at `row`. -/
structure Operands (ok : Word → Prop) (z : Word × Nat) (sp : Word) (m : Memory) (tx row : Word)
    (i : Nat) (body : TxBody) (input : TxIn) : Prop where
  /-- The header is a caller range. -/
  header : Foreign ok z sp tx 56
  /-- It is aligned. -/
  even : tx.toNat % 8 = 0
  /-- The version is at offset 48. -/
  version : (readLE m (tx + 48#64) 4).truncate 32 = body.version.toBitVec
  /-- The lock time is at offset 52. -/
  lockTime : (readLE m (tx + 52#64) 4).truncate 32 = body.lockTime.toBitVec
  /-- The input vector starts at the first header word. -/
  rows : readLE m tx 8 + word (104 * i) = row
  /-- It has one 104-byte record for each input. -/
  inputGap : (readLE m (tx + 8#64) 8).toNat = (readLE m tx 8).toNat + 104 * body.inputs.val.length
  /-- The input count is in the supported range. -/
  inputCount : body.inputs.val.length ≤ 2 ^ 15
  /-- The output vector has one 40-byte record for each output. -/
  outputGap : (readLE m (tx + 32#64) 8).toNat =
    (readLE m (tx + 24#64) 8).toNat + 40 * body.outputs.val.length
  /-- The output count is in the supported range. -/
  outputCount : body.outputs.val.length ≤ 2 ^ 17
  /-- The signed input is in the transaction. -/
  signed : body.inputs.val[i]? = some input
  /-- Its record is a caller range. -/
  record : Foreign ok z sp row 76
  /-- The record is aligned. -/
  rowEven : row.toNat % 8 = 0
  /-- The outpoint hash is at the start of the record. -/
  txid : argument m row 32#64 = input.prevout.txid.bytes
  /-- The output number follows it. -/
  vout : (readLE m (row + 32#64) 4).truncate 32 = input.prevout.vout.toBitVec
  /-- The sequence is at offset 72. -/
  sequence : (readLE m (row + 72#64) 4).truncate 32 = input.sequence.toBitVec
  /-- An output with the index of the signed input has an aligned record. -/
  output : ∀ out, body.outputs.val[i]? = some out → ∃ at_ data,
    readLE m (tx + 24#64) 8 + word (40 * i) = at_ ∧ at_.toNat % 8 = 0 ∧
      OutputRow ok z sp m at_ data out

variable {ok : Word → Prop} {z : Word × Nat} {sp tx row : Word} {m heap : Memory}
  {os : List (Word × Nat)} {i : Nat} {body : TxBody} {input : TxIn}

/-- The transaction survives every write in the block. -/
theorem Operands.after (h : Operands ok z sp m tx row i body input)
    (keep : Changes (spots sp os) m heap) (fit : Within z os) :
    Operands ok z sp heap tx row i body input := by
  have field (o k : Nat) (fits : o + k ≤ 56) :=
    (h.header.field o k fits).keep keep fit
  have first := (h.header.head 8 (by decide)).keep keep fit
  exact { h with
    version := field 48 4 (by decide) ▸ h.version
    lockTime := field 52 4 (by decide) ▸ h.lockTime
    rows := first ▸ h.rows
    inputGap := by rw [field 8 8 (by decide), first]; exact h.inputGap
    outputGap := by rw [field 32 8 (by decide), field 24 8 (by decide)]; exact h.outputGap
    txid := (keep.argument ((h.record.head 32 (by decide)).2.clear fit)).trans h.txid
    vout := (h.record.field 32 4 (by decide)).keep keep fit ▸ h.vout
    sequence := (h.record.field 72 4 (by decide)).keep keep fit ▸ h.sequence
    output := fun out at_ => by
      obtain ⟨a, data, eq, even, rec⟩ := h.output out at_
      exact ⟨a, data, by rw [field 24 8 (by decide)]; exact eq, even, rec.after keep fit⟩ }

/-- The index names an input and fits in 32 bits. -/
theorem Operands.valid (h : Operands ok z sp m tx row i body input) :
    i < body.inputs.val.length ∧ i < 2 ^ 15 := by
  obtain ⟨lt, -⟩ := List.getElem?_eq_some_iff.mp h.signed
  have := h.inputCount
  exact ⟨lt, by omega⟩

/-- Two shifts and an addition multiply an index by the size of an output
record. -/
theorem scale (i : Nat) : (word i <<< 2 + word i) <<< 3 = word (40 * i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [word, BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  omega

end BtcLean.Impl.ISA.Core.Bip341
