import BtcLean.Impl.ISA.Spend.BodyAligned

/-!
  # The edited signing copy of a Go transaction

  btcd edits a copy of the transaction for the legacy signature hash. This
  module states which reads of the edited copy give the transaction that the
  hash serializes.

  Checked claims:
  * If the rows and the header of the copy hold the edited fields, the copy
    decodes to the modified transaction of the legacy signature hash.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash BtcLean.Serialize

namespace TxRead

variable {P : Word → Prop} {m heap : Memory} {base row : Word}

/-- The reads of the edited copy that the legacy signature hash needs. -/
structure Edited (m heap : Memory) (tx work : Word) (index : Nat) (code : Script)
    (hashType : UInt32) : Prop where
  /-- The version is copied. -/
  version : (readLE heap work 8).truncate 32 = (readLE m tx 8).truncate 32
  /-- The lock time is copied. -/
  lockTime : (readLE heap (work + 56) 8).truncate 32 = (readLE m (tx + 56) 8).truncate 32
  /-- ANYONECANPAY keeps one input. -/
  numIn : count heap (work + 8) = if anyoneCanPay hashType then 1 else count m (tx + 8)
  /-- NONE keeps no output, and SINGLE keeps those up to the index. -/
  numOut : count heap (work + 32) = if isNone hashType then 0 else
    if isSingle hashType then index + 1 else count m (tx + 32)
  /-- Each input holds the edited record of its original position. -/
  input : ∀ j < count heap (work + 8),
    TxRead.input heap (entry heap (work + 8) j) =
      LegacyInputs.replace code index hashType (if anyoneCanPay hashType then index else j)
        (TxRead.input m (entry m (tx + 8) (if anyoneCanPay hashType then index else j)))
  /-- Each output holds the edited record of its original position. -/
  output : ∀ j < count heap (work + 32),
    TxRead.output heap (entry heap (work + 32) j) =
      if isSingle hashType ∧ j < index then blankOutput else
        TxRead.output m (entry m (tx + 32) j)

variable {tx work : Word} {index : Nat} {code : Script} {hashType : UInt32}

/-- The edited copy decodes to the transaction that the legacy hash signs. -/
theorem Edited.body (e : Edited m heap tx work index code hashType)
    (valid : index < count m (tx + 8))
    (regular : ¬(isSingle hashType ∧ count m (tx + 32) ≤ index)) :
    TxRead.body heap work = LegacySigning.modified (TxRead.body m tx) index code hashType := by
  have ins : table heap (work + 8) TxRead.input =
      LegacyInputs.signing code index hashType (TxRead.body m tx).inputs := by
    apply Subtype.ext
    by_cases one : anyoneCanPay hashType = true
    · have size := e.numIn
      rw [ite_eq_left one] at size
      have at_ := e.input 0 (by omega)
      rw [ite_eq_left one, LegacyInputs.selected] at at_
      rw [LegacyInputs.signing_single one (by rw [body_inputs]; exact valid)]
      apply List.ext_getElem
      · rw [table_length, size, List.length_singleton]
      intro j hj hk
      obtain rfl : j = 0 := by simpa using hk
      rw [table_get, List.getElem_singleton, at_]
      exact congrArg (fun x : TxIn => { x with scriptSig := code }) (table_get _).symm
    have size := e.numIn
    rw [ite_eq_right one] at size
    simp only [LegacyInputs.signing, one, Bool.false_eq_true, ↓reduceIte, LegacyInputs.patched_eq]
    apply List.ext_getElem
    · rw [List.length_mapIdx, body_inputs, table_length, size]
    intro j hj hk
    have at_ := e.input j (table_length (read := TxRead.input) ▸ hj)
    simp only [ite_eq_right one] at at_
    rw [table_get, List.getElem_mapIdx, at_]
    exact congrArg _ (table_get _).symm
  have outs : table heap (work + 32) TxRead.output =
      LegacyOutputs.signing index hashType (TxRead.body m tx).outputs := by
    apply Subtype.ext
    have size := e.numOut
    by_cases none : isNone hashType = true
    · rw [ite_eq_left none] at size
      simp only [LegacyOutputs.signing, none, ↓reduceIte]
      exact List.length_eq_zero_iff.mp (table_length.trans size)
    rw [ite_eq_right none] at size
    by_cases single : isSingle hashType = true
    · have below : index < count m (tx + 32) := Nat.lt_of_not_ge fun h => regular ⟨single, h⟩
      rw [ite_eq_left single] at size
      simp only [LegacyOutputs.signing, none, single, Bool.false_eq_true, ↓reduceIte,
        LegacyOutputs.selected]
      apply List.ext_getElem
      · rw [table_length, size, List.length_mapIdx, List.length_take, body_outputs]
        omega
      intro j hj hk
      have at_ := e.output j (table_length (read := TxRead.output) ▸ hj)
      rw [table_get, List.getElem_mapIdx, List.getElem_take, at_]
      by_cases early : j < index
      · rw [ite_eq_left ⟨single, early⟩, ite_eq_left early]
      rw [ite_eq_right (fun h => early h.2), ite_eq_right early]
      exact (table_get _).symm
    rw [ite_eq_right single] at size
    simp only [LegacyOutputs.signing, none, single, Bool.false_eq_true, ↓reduceIte]
    apply List.ext_getElem
    · rw [table_length, size, body_outputs]
    intro j hj hk
    have at_ := e.output j (table_length (read := TxRead.output) ▸ hj)
    rw [table_get, at_, ite_eq_right (fun h => single h.1)]
    exact (table_get _).symm
  unfold LegacySigning.modified
  rw [← ins, ← outs]
  simp only [TxRead.body, e.version, e.lockTime]

end TxRead

end BtcLean.Impl.ISA.Spend
