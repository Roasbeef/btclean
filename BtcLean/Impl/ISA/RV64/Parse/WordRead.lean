import BtcLean.Crypto.Hash256
import BtcLean.Impl.ISA.RV64.Parse.DecodeWord

/-!
  # Fixed fields of the specification's decoder and their bytes in memory

  Checked claims:
  * `word32_some`, `word32_none`: the decoder takes four bytes for a number of
    32 bits. A copy of these bytes in memory is the number.
  * `hash_some`, `hash_none`: the decoder takes 32 bytes for a hash.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize
open Chain Wide

variable {bs : List UInt8}

/-- A memory that holds the bytes at address 0. -/
private theorem somewhere (small : bs.length < 2 ^ 64) :
    Spells 0#64 bs fun x => (bs.getD x.toNat 0).toBitVec := fun i lt => by
  simp only [word, BitVec.zero_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt,
    Option.getD_some]

/-- The number and its bytes in memory. -/
theorem word32_some (enough : 4 ≤ bs.length) : ∃ v : UInt32,
    Codec.decode bs = some (v, bs.drop 4) ∧
      ∀ a m, Spells a (bs.take 4) m → readLE m a 4 = v.toBitVec.setWidth 64 := by
  have few : (bs.take 4).length = 4 := by simp; omega
  obtain ⟨v, found, _⟩ := decode_word (n := 4) enough (somewhere (bs := bs.take 4) (by omega))
  refine ⟨⟨v⟩, ?_, fun a m text => ?_⟩
  · change (decodeBitVecLE 4 bs).map _ = _
    rw [found]
    rfl
  · obtain ⟨v', found', value⟩ := decode_word (n := 4) enough text
    obtain rfl : v = v' := congrArg Prod.fst (Option.some.inj (found.symm.trans found'))
    apply BitVec.eq_of_toNat_eq
    rw [readLE_toNat _ _ (by decide), ← value, BitVec.toNat_setWidth, Nat.mod_eq_of_lt]
    exact Nat.lt_trans v.isLt (by decide)

/-- Fewer bytes are not enough. -/
theorem word32_none (few : bs.length < 4) : Codec.decode (α := UInt32) bs = none := by
  change (decodeBitVecLE 4 bs).map _ = none
  rw [decode_short few]
  rfl

/-- The hash and its bytes. -/
theorem hash_some (enough : 32 ≤ bs.length) : ∃ h : Hash256,
    Codec.decode bs = some (h, bs.drop 32) ∧ h.bytes = bs.take 32 :=
  ⟨⟨bs.take 32, List.length_take_of_le enough⟩, dite_eq_left enough, rfl⟩

/-- Fewer bytes are not enough. -/
theorem hash_none (few : bs.length < 32) : Codec.decode (α := Hash256) bs = none :=
  dite_eq_right (by omega)

end BtcLean.Impl.ISA.RV64.Parse
