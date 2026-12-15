import BtcLean.Impl.ISA.Spend.TxCopyEdit
import BtcLean.Impl.ISA.Spend.TxRead
import BtcLean.Impl.ISA.Spend.LegacyInputBytes

/-!
  # Reading the signing inputs after both edits

  Only the script length controls the read. In particular, a
  four-byte scriptCode with capacity 25 contributes four bytes.

  Checked claims:
  * Each updated input reads back as the corresponding legacy record.
  * The full slice and the one-element ANYONECANPAY slice give the
    exact counted input list for their respective hash types.
  * Encoding those key-hash inputs gives the legacy sighash input bytes.
-/

namespace BtcLean.Impl.ISA.Spend.TxCopy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash BtcLean.Serialize

variable {m : Memory} {body : TxBody} {i j : Nat} {ptr base : Word}
  {code : Script} {method : UInt32} {hash sig : List UInt8}

/-- NONE and SINGLE visit the entire input vector during the
sequence pass. The other base types leave the sequences alone. -/
def sequenceCount (method : UInt32) (n : Nat) : Nat :=
  if isNone method || isSingle method then n else 0

/-- Reading the script field returns the measured bytes at the signed
slot and the empty script at every other slot. -/
theorem SigningHeader.read (header : SigningHeader m j i ptr code.code.val.length)
    (bytes : ∀ k (hk : k < code.code.val.length), m (ptr + word k) = code.code.val[k].toBitVec) :
    TxRead.script m (row j + 40) = if j == i then code else emptyScript := by
  obtain ⟨addr, len, _⟩ := header
  have off : row j + 40 + 8 = row j + 48 := by rw [BitVec.add_assoc]; rfl
  by_cases atIndex : j = i
  · simp only [atIndex, ↓reduceIte, beq_self_eq_true] at addr len ⊢
    refine congrArg Script.mk (Subtype.ext (TxRead.readSlice addr ?_ code.code.property bytes))
    rw [← atIndex, off, atIndex, len]
  simp only [atIndex, ↓reduceIte, beq_eq_false_iff_ne.mpr atIndex, Bool.false_eq_true] at addr len ⊢
  apply congrArg Script.mk
  apply Subtype.ext
  change TxRead.slice m (row j + 40) = []
  exact TxRead.readSlice addr (by rw [off, len]; rfl) (by decide) (by simp)

/-- The updated row at each position gives precisely that position's
legacy-script and sequence replacement, even for equal source records. -/
theorem InputPass.record
    (pass : InputPass m body i ptr code.code.val.length body.inputs.val.length
      (sequenceCount method body.inputs.val.length))
    (bytes : ∀ k (hk : k < code.code.val.length), m (ptr + word k) = code.code.val[k].toBitVec)
    (valid : j < body.inputs.val.length) :
    TxRead.input m (row j) = LegacyInputs.replace code i method j body.inputs.val[j] := by
  have id : ShaReply.argument m (row j) 32 = body.inputs.val[j].prevout.txid.val :=
    ShaReply.reads (by rw [body.inputs.val[j].prevout.txid.property]; rfl)
      (by rw [body.inputs.val[j].prevout.txid.property]; decide) (pass.id j valid)
  have seq : (j < sequenceCount method body.inputs.val.length ∧ j ≠ i) ↔
      (!(j == i) && (isNone method || isSingle method)) = true := by
    unfold sequenceCount
    split <;> simp_all only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
      and_true, false_and, and_false, Nat.not_lt_zero, true_and, Bool.false_eq_true]
  unfold TxRead.input LegacyInputs.replace
  rw [pass.vout j valid, pass.sequence j valid, (pass.script j valid valid).read bytes]
  simp only [seq]
  congr 2
  exact Subtype.ext id

/-- The signing header names the full pointer vector, or its selected
element for ANYONECANPAY. -/
def SigningSlice (m : Memory) (base : Word) (i n : Nat) (method : UInt32) : Prop :=
  readLE m base 8 = (if anyoneCanPay method then inputTable + word (8 * i) else inputTable) ∧
  readLE m (base + 8) 8 = (if anyoneCanPay method then 1 else word n)

/-- Reading the edited pointer table through the signing header gives
the exact legacy input list, with all edits evaluated at the original indices. -/
theorem InputPass.signing
    (pass : InputPass m body i ptr code.code.val.length body.inputs.val.length
      (sequenceCount method body.inputs.val.length))
    (valid : i < body.inputs.val.length)
    (slice : SigningSlice m base i body.inputs.val.length method)
    (bytes : ∀ k (hk : k < code.code.val.length), m (ptr + word k) = code.code.val[k].toBitVec) :
    TxRead.table m base TxRead.input = LegacyInputs.signing code i method body.inputs := by
  apply Subtype.ext
  obtain ⟨addr, len⟩ := slice
  by_cases one : anyoneCanPay method = true
  · simp only [one, ↓reduceIte] at addr len
    rw [LegacyInputs.signing_single one valid]
    apply List.ext_getElem
    · simp only [TxRead.table, List.length_ofFn, len]; rfl
    intro j _ hj
    have j0 : j = 0 := by simpa using hj
    subst j
    simp only [TxRead.table, List.getElem_ofFn, addr, Nat.mul_zero, word, BitVec.add_zero,
      List.getElem_cons_zero]
    rw [pass.slot i valid, pass.record bytes valid, LegacyInputs.selected]
  simp only [ite_eq_right one] at addr len
  simp only [LegacyInputs.signing, ite_eq_right one, LegacyInputs.patched_eq]
  apply List.ext_getElem
  · simp only [TxRead.table, List.length_ofFn, len, word, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt body.inputs.property, List.length_mapIdx]
  intro j _ hj
  have h : j < body.inputs.val.length := by simpa using hj
  simp only [TxRead.table, List.getElem_ofFn, addr, pass.slot _ h, pass.record bytes h,
    List.getElem_mapIdx]

/-- For the two possible key-hash scripts, encoding the table read from
memory yields exactly the counted input portion of the legacy preimage. -/
theorem InputPass.keyHash (size : hash.length = 20)
    (pass : InputPass m body i ptr (keyHashCode hash sig).length body.inputs.val.length
      (sequenceCount method body.inputs.val.length))
    (valid : i < body.inputs.val.length)
    (slice : SigningSlice m base i body.inputs.val.length method)
    (bytes : ∀ k (hk : k < (keyHashCode hash sig).length),
      m (ptr + word k) = (keyHashCode hash sig)[k].toBitVec) :
    Codec.encode (TxRead.table m base TxRead.input) =
      legacyInputs (keyHashCode hash sig) (inputCommitments body) i method := by
  rw [pass.signing (code := LegacyInputs.keyHashScript hash sig size) valid slice bytes]
  exact LegacyInputs.keyHash_inputs size valid

end BtcLean.Impl.ISA.Spend.TxCopy
