import BtcLean.Impl.ISA.RV64.KeyPathData
import BtcLean.Script.Spend.WitnessProgram

/-!
  # The signature budget of a tapscript in btcd on RV64

  verifyWitnessProgram adds up the serialized size of the witness from the lengths of the
  items, and it stores this size plus 50 as a 32-bit number.

  Checked claims:
  * The stored number is the BIP342 budget of the witness.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (witnessSerializedSize)

variable {m : Memory} {wit : Word} {witness : List (List UInt8)}

/-- The size of the CompactSize encoding of a number. -/
theorem prefixWord_eq {l : Nat} (small : l < 2 ^ 64) :
    prefixWord (word l) = word (CompactSize.encode (UInt64.ofNat l)).length := by
  have value : (UInt64.ofNat l).toNat = l := UInt64.toNat_ofNat_of_lt' small
  have number : (word l).toNat = l := by
    rw [word, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt small
  unfold prefixWord CompactSize.encode
  simp only [UInt64.lt_iff_toNat_lt, value, number, show UInt64.toNat 253 = 253 from rfl,
    show UInt64.toNat (2 ^ 16) = 2 ^ 16 from rfl, show UInt64.toNat (2 ^ 32) = 2 ^ 32 from rfl]
  split_ifs <;> simp [CompactSize.encodeFixedWidth, Serialize.encodeBitVecLE_length, word]

/-- The size of one item with its length. -/
private def itemSize (item : List UInt8) : Nat :=
  (CompactSize.encode (UInt64.ofNat item.length)).length + item.length

/-- The loop adds up the sizes of the items. -/
private theorem rows_eq (rows : ∀ (j : Nat) (lt : j < witness.length),
      readLE m (wit + word (24 * j) + 8) 8 = word witness[j].length)
    (short : ∀ x ∈ witness, x.length < 2 ^ 64) :
    ∀ n ≤ witness.length, rowsWeight m wit n = word ((witness.take n).map itemSize).sum := by
  intro n
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro le
    rw [rowsWeight, ih (by omega), rows n le, prefixWord_eq (short _ (List.getElem_mem le)),
      List.take_succ_eq_append_getElem le, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, itemSize,
      word, BitVec.ofNat_add]

/-- The function stores the BIP342 budget. -/
theorem witnessBudget_eq (rows : ∀ (j : Nat) (lt : j < witness.length),
      readLE m (wit + word (24 * j) + 8) 8 = word witness[j].length)
    (short : ∀ x ∈ witness, x.length < 2 ^ 64) (few : witness.length < 2 ^ 64)
    (small : witnessSerializedSize witness + 50 < 2 ^ 32) :
    witnessBudget m wit witness.length =
      (BitVec.ofInt 32 (witnessSerializedSize witness + 50 : Nat)).zeroExtend 64 := by
  have total : prefixWord (word witness.length) + rowsWeight m wit witness.length =
      word (witnessSerializedSize witness) := by
    rw [prefixWord_eq few, rows_eq rows short _ le_rfl, List.take_length]
    simp only [witnessSerializedSize, word, BitVec.ofNat_add]
    rfl
  unfold witnessBudget
  rw [total]
  rw [BitVec.ofInt_natCast]
  generalize witnessSerializedSize witness = l at small
  apply BitVec.eq_of_toNat_eq
  rw [show (50 : Word) = BitVec.ofNat 64 50 from rfl,
    show (0xffffffff : Word) = BitVec.ofNat 64 (2 ^ 32 - 1) from rfl]
  simp only [word, BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  rw [show (2 ^ 32 - 1) % 2 ^ 64 = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

end BtcLean.Impl.ISA.RV64.WitnessKeyPath
