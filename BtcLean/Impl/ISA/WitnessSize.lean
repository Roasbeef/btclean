import BtcLean.Impl.ISA.KeyPathWitness
import BtcLean.Script.Spend.WitnessProgram

/-!
  # The size of a witness, as btcd computes it

  At the start of a Taproot spend btcd adds up the serialized size of the
  witness. This size and 50 give the budget for the signatures of a tapscript.
  The code works on machine words, and it reads only the lengths of the items.
  The layout is the same on both architectures.

  Checked claims:
  * The sum of the code is the serialized size of the witness and 50.
-/

namespace BtcLean.Impl.ISA.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop (Row Rows Witnessed)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (witnessSerializedSize)

variable {m : Memory} {wit : Word} {items : List Item} {n : Nat}

/-- The number of bytes that hold a length. -/
def prefixSize (size : Word) : Word :=
  if size.toNat < 0xfd then 1 else if size.toNat ≤ 0xffff then 3
  else if size.toNat ≤ 0xffffffff then 5 else 9

/-- The length of the item with the number `j`. -/
abbrev itemSize (m : Memory) (wit : Word) (j : Nat) : Word := readLE m (wit + word (24 * j) + 8) 8

/-- The size of the first `n` items with their lengths. -/
def itemSizes (m : Memory) (wit : Word) : Nat → Word
  | 0 => 0
  | n + 1 => itemSizes m wit n + (prefixSize (itemSize m wit n) + itemSize m wit n)

/-- The budget that btcd computes for the signatures of a tapscript. -/
def witnessBudget (m : Memory) (wit : Word) (n : Nat) : Word :=
  prefixSize (word n) + itemSizes m wit n + 50

/-- The code counts the bytes of a length as CompactSize does. -/
theorem prefixSize_rule (small : n < 2 ^ 64) :
    prefixSize (word n) = word (CompactSize.encode (UInt64.ofNat n)).length := by
  have value : (word n).toNat = n := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  have less (k : Nat) (lt : k < 2 ^ 64) : UInt64.ofNat n < UInt64.ofNat k ↔ n < k := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt small,
      Nat.mod_eq_of_lt lt]
  have one : UInt64.ofNat n < 253 ↔ n < 253 := less 253 (by decide)
  have two : UInt64.ofNat n < 2 ^ 16 ↔ n < 2 ^ 16 :=
    (by decide : UInt64.ofNat (2 ^ 16) = 2 ^ 16) ▸ less (2 ^ 16) (by decide)
  have three : UInt64.ofNat n < 2 ^ 32 ↔ n < 2 ^ 32 :=
    (by decide : UInt64.ofNat (2 ^ 32) = 2 ^ 32) ▸ less (2 ^ 32) (by decide)
  unfold prefixSize CompactSize.encode
  rw [value]
  by_cases a : n < 253
  · rw [ite_eq_left a, ite_eq_left (one.mpr a)]
    rfl
  rw [ite_eq_right a, ite_eq_right fun h => a (one.mp h)]
  by_cases b : n < 2 ^ 16
  · rw [ite_eq_left (by omega), ite_eq_left (two.mpr b), List.length_cons,
      CompactSize.encodeFixedWidth_length]
    rfl
  rw [ite_eq_right (by omega), ite_eq_right fun h => b (two.mp h)]
  by_cases c : n < 2 ^ 32
  · rw [ite_eq_left (by omega), ite_eq_left (three.mpr c), List.length_cons,
      CompactSize.encodeFixedWidth_length]
    rfl
  rw [ite_eq_right (by omega), ite_eq_right fun h => c (three.mp h), List.length_cons,
    CompactSize.encodeFixedWidth_length]
  rfl

/-- The sum for the rows of the items. The last item of the witness is the first one of the
list. -/
theorem itemSizes_rule (rows : Rows m wit items)
    (small : ∀ x ∈ items, x.bytes.length < 2 ^ 64) :
    itemSizes m wit items.length = word ((items.map Item.bytes).reverse.map fun bytes =>
      (CompactSize.encode (UInt64.ofNat bytes.length)).length + bytes.length).sum := by
  induction items with
  | nil => rfl
  | cons x rest ih =>
    have size : itemSize m wit rest.length = word x.bytes.length := rows.1.2.1
    rw [List.length_cons, itemSizes, ih rows.2 fun y mem => small y (.tail _ mem), size,
      prefixSize_rule (small x (.head _))]
    simp only [List.map_cons, List.reverse_cons, List.map_append, List.sum_append, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero, word, BitVec.ofNat_add]

/-- The budget is the serialized size of the witness and 50. -/
theorem witnessBudget_rule (rows : Rows m wit items)
    (small : ∀ x ∈ items, x.bytes.length < 2 ^ 64) (few : items.length < 2 ^ 64) :
    witnessBudget m wit items.length =
      word (witnessSerializedSize (items.map Item.bytes).reverse + 50) := by
  rw [witnessBudget, itemSizes_rule rows small, prefixSize_rule few, witnessSerializedSize]
  simp only [List.length_reverse, List.length_map, word, BitVec.ofNat_add]
  rfl

/-- The sum depends only on the rows. -/
theorem itemSizes_kept {heap : Memory}
    (same : ∀ j, j < n → itemSize heap wit j = itemSize m wit j) :
    itemSizes heap wit n = itemSizes m wit n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [itemSizes, itemSizes, ih fun j lt => same j (Nat.lt_succ_of_lt lt),
      same n (Nat.lt_succ_self n)]

end BtcLean.Impl.ISA.Taproot
