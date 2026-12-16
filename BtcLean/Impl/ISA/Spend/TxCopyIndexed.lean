import BtcLean.Impl.ISA.Spend.TxCopySigning
import BtcLean.Impl.ISA.Spend.LegacySigning

/-!
  # Reading one input from the legacy signing slice

  A one-element ANYONECANPAY slice still uses the original row number.
  Keeping that number visible identifies both the copied record and the
  script pointer used by the serializer.

  Checked claims:
  * Each measured table slot resolves to its original edited row.
  * All five fields of the effective input come from that row.
-/

namespace BtcLean.Impl.ISA.Spend.TxCopy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash

variable {m : Memory} {body : TxBody} {i j n : Nat} {ptr base : Word}
  {code : Script} {method : UInt32} {x : TxIn}

/-- The original row number for a given position in the effective input list. -/
def position (i j : Nat) (method : UInt32) : Nat :=
  if anyoneCanPay method then i else j

/-- The measured slot and all fields of one record in the effective vector. -/
structure Indexed (m : Memory) (base : Word) (i j n : Nat) (ptr : Word) (code : Script)
    (method : UInt32) (x : TxIn) : Prop where
  /-- The original record lies within the copied table. -/
  valid : position i j method < n
  /-- The actual header and offset identify that original slot. -/
  address : readLE m base 8 + word (8 * j) = inputTable + word (8 * position i j method)
  /-- Loading the slot from the measured table finds its copied record. -/
  slot : readLE m (readLE m base 8 + word (8 * j)) 8 = row (position i j method)
  /-- Only the original signing row points to the locking program. -/
  header : SigningHeader m (position i j method) i ptr code.code.val.length
  /-- Reading the record gives the actual effective input. -/
  record : TxRead.input m (row (position i j method)) = x

/-- Reading the edited pointer vector at an active effective index gives the
corresponding transformed input, including the singleton ANYONECANPAY case. -/
theorem InputPass.indexed
    (pass : InputPass m body i ptr code.code.val.length body.inputs.val.length
      (sequenceCount method body.inputs.val.length))
    (valid : i < body.inputs.val.length)
    (slice : SigningSlice m base i body.inputs.val.length method)
    (bytes : ∀ k (hk : k < code.code.val.length), m (ptr + word k) = code.code.val[k].toBitVec)
    (active : j < (LegacySigning.modified body i code method).inputs.val.length) :
    Indexed m base i j body.inputs.val.length ptr code method
      (LegacySigning.modified body i code method).inputs.val[j] := by
  have index : position i j method < body.inputs.val.length ∧
      readLE m base 8 + word (8 * j) = inputTable + word (8 * position i j method) := by
    rw [slice.1, position]
    change j < (LegacyInputs.signing code i method body.inputs).val.length at active
    split
    · rename_i one
      rw [LegacyInputs.signing_single one valid] at active
      have zero : j = 0 := by simpa using active
      exact ⟨valid, by simp [zero, word]⟩
    rename_i full
    simp only [LegacyInputs.signing, ite_eq_right full, LegacyInputs.patched_eq,
      List.length_mapIdx] at active
    exact ⟨active, rfl⟩
  have slot := pass.slot _ index.1
  rw [← index.2] at slot
  refine ⟨index.1, index.2, slot, pass.script _ index.1 index.1, ?_⟩
  have same : (LegacySigning.modified body i code method).inputs =
      TxRead.table m base TxRead.input := (pass.signing valid slice bytes).symm
  rw [← slot]
  generalize (LegacySigning.modified body i code method).inputs = inputs at same active ⊢
  subst inputs
  simp only [TxRead.table, List.getElem_ofFn]

/-- The effective input fields are exactly the hash slice, index word,
measured script length and payload, and sequence word at the active row. -/
theorem Indexed.fields (entry : Indexed m base i j n ptr code method x) :
    let src := row (position i j method)
    ShaReply.argument m src 32 = x.prevout.txid.val ∧
    (readLE m (src + 32) 4).truncate 32 = x.prevout.vout.toBitVec ∧
    readLE m (src + 48) 8 = word x.scriptSig.code.val.length ∧
    ShaReply.argument m (readLE m (src + 40) 8) (readLE m (src + 48) 8) = x.scriptSig.code.val ∧
    (readLE m (src + 88) 4).truncate 32 = x.sequence.toBitVec := by
  rw [← entry.record]
  intro src
  have off : src + 40 + 8 = src + 48 := by rw [BitVec.add_assoc]; rfl
  refine ⟨rfl, rfl, ?_, ?_, rfl⟩
  · change _ = word (TxRead.slice m (src + 40)).length
    rw [TxRead.slice, off, ShaReply.argument, List.length_ofFn]
    simp [word]
  change _ = TxRead.slice m (src + 40)
  rw [TxRead.slice, off]

end BtcLean.Impl.ISA.Spend.TxCopy
