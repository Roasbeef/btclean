import BtcLean.Impl.ISA.Spend.BodyAligned
import BtcLean.Impl.ISA.Spend.BodySized
import BtcLean.Script.Sighash.WitnessV0

/-!
  # The length of the locking scripts of a transaction in memory

  Checked claims:
  * No locking script is longer than the serialized transaction.
-/

namespace BtcLean.Impl.ISA.Spend.TxRead

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize

variable {m : Memory} {base : Word} {j : Nat}

/-- An element of a list is not longer than the encoding of the list. -/
private theorem elem_short {α : Type} [Codec α] {x : α} {xs : List α} (mem : x ∈ xs) :
    (Codec.encode x).length ≤ (encodeElems xs).length := by
  induction mem with
  | head => simp [encodeElems]
  | tail _ _ ih => simp only [encodeElems, List.length_append]; omega

/-- The locking scripts of a transaction shorter than 1 GiB are shorter. -/
theorem Sized.lock (h : Sized m base) (lt : j < count m (base + 32)) :
    count m (entry m (base + 32) j + 8) < 2 ^ 30 := by
  refine Nat.lt_of_le_of_lt ?_ h.short
  have mem : output m (entry m (base + 32) j) ∈ (body m base).outputs.val :=
    List.mem_ofFn.mpr ⟨⟨j, lt⟩, rfl⟩
  have size : (output m (entry m (base + 32) j)).scriptPubKey.code.val.length =
      count m (entry m (base + 32) j + 8) := List.length_ofFn
  have one := elem_short mem
  have all (tx : TxBody) : (encodeElems tx.outputs.val).length ≤ (Codec.encode tx).length := by
    change _ ≤ (Codec.encode tx.version ++ (Codec.encode tx.inputs ++
      ((CompactSize.encode _ ++ encodeElems tx.outputs.val) ++ Codec.encode tx.lockTime))).length
    simp only [List.length_append]
    omega
  have inner (x : TxOut) : x.scriptPubKey.code.val.length ≤ (Codec.encode x).length := by
    change _ ≤ (Codec.encode x.value ++ Codec.encode x.scriptPubKey).length
    rw [← Script.Sighash.serializeScriptCode_eq_encode, Script.Sighash.serializeScriptCode]
    simp only [List.length_append]
    omega
  have := all (body m base)
  have := inner (output m (entry m (base + 32) j))
  omega

end BtcLean.Impl.ISA.Spend.TxRead
