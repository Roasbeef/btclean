import BtcLean.Impl.ISA.RV64.Parse.StreamAt
import BtcLean.Serialize.CompactSize

/-!
  # Decoded numbers and bytes in memory

  The specification decodes numbers from lists of bytes. Core copies the same
  bytes to memory and loads them as one word.

  Checked claims:
  * `decode_word`: the decoded number is the number in memory.
  * `size_small`, `size_wide`, `size_short`: the CompactSize decoder in terms
    of the first byte and of the number behind it.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize
open Chain

variable {m : Memory} {a : Word} {bs t : List UInt8} {n least : Nat} {h : UInt8}

/-- A word that holds a number has its value. -/
theorem word_is {v : Word} (small : n < 2 ^ 64) (eq : BitVec.ofNat 64 n = v) : n = v.toNat := by
  rw [← eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

/-- The decoder reads the number that the bytes form in memory. -/
theorem decode_word (enough : n ≤ bs.length) (copied : Spells a (bs.take n) m) :
    ∃ v, decodeBitVecLE n bs = some (v, bs.drop n) ∧ v.toNat = number m a n := by
  induction n generalizing a bs with
  | zero => exact ⟨0#0, rfl, rfl⟩
  | succ n ih =>
    obtain - | ⟨b, bs⟩ := bs
    · simp at enough
    simp only [List.length_cons, Nat.add_le_add_iff_right] at enough
    have first := copied 0 (by simp)
    have rest : Spells (a + BitVec.ofNat 64 1) (bs.take n) m := fun i lt => by
      have := copied (i + 1) (by simp at lt ⊢; omega)
      rw [BitVec.add_assoc, word, ← BitVec.ofNat_add, Nat.add_comm]
      simpa [word] using this
    obtain ⟨v, found, value⟩ := ih enough rest
    refine ⟨v ++ b.toBitVec, by simp [decodeBitVecLE, decodeByte, found], ?_⟩
    have split := number_split m a 1 n
    rw [Nat.add_comm 1 n, ← value] at split
    rw [split]
    simp only [word, BitVec.add_zero, List.take_succ_cons,
      List.getElem_cons_zero] at first
    simp only [number, BitVec.add_zero, first, BitVec.toNat_append]
    rw [Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt b.toBitVec.isLt]
    omega

/-- The decoder refuses if there are too few bytes. -/
theorem decode_short (few : bs.length < n) : decodeBitVecLE n bs = none := by
  induction n generalizing bs with
  | zero => simp at few
  | succ n ih =>
    obtain - | ⟨b, bs⟩ := bs
    · rfl
    · simp [decodeBitVecLE, decodeByte, ih (by simpa using few)]

/-- The largest size that Core accepts. -/
def sizeLimit : Nat := 33554432

/-- The CompactSize decoder with the limit of Core. -/
def readSize (bs : List UInt8) : Option (UInt64 × List UInt8) :=
  (CompactSize.decode bs).filter fun x => decide (x.1.toNat ≤ sizeLimit)

/-- An accepted size is at most the limit. -/
theorem size_limit {x : UInt64} {rest : List UInt8} (found : readSize bs = some (x, rest)) :
    x.toNat ≤ sizeLimit := by
  simp only [readSize, Option.filter_eq_some_iff, decide_eq_true_eq] at found
  exact found.2

/-- The decoder takes at least one byte. -/
theorem size_takes {x : UInt64} {rest : List UInt8} (found : readSize bs = some (x, rest)) :
    rest.length < bs.length := by
  simp only [readSize, Option.filter_eq_some_iff] at found
  obtain rfl := CompactSize.decode_canonical _ _ _ found.1
  have some : 0 < (CompactSize.encode x).length := by
    unfold CompactSize.encode
    split_ifs <;> simp
  rw [List.length_append]
  omega

/-- An empty stream has no size. -/
theorem size_nil : readSize [] = none := rfl

/-- One byte is enough for a small size. -/
theorem size_small (small : h.toNat < 253) : readSize (h :: t) = some (h.toUInt64, t) := by
  have lt : h < 0xFD := UInt8.lt_iff_toNat_lt.mpr small
  have le : h.toNat ≤ sizeLimit := by
    unfold sizeLimit
    omega
  simp [readSize, CompactSize.decode, lt, Option.filter, le]

private theorem fixed (enough : n ≤ t.length) (small : 8 * n ≤ 64)
    (copied : Spells a (t.take n) m) :
    (CompactSize.decodeFixedWidth n least t).filter
      (fun x => decide (x.1.toNat ≤ sizeLimit)) =
      if least ≤ number m a n ∧ number m a n ≤ sizeLimit then
        some (⟨BitVec.ofNat 64 (number m a n)⟩, t.drop n) else none := by
  obtain ⟨v, found, value⟩ := decode_word enough copied
  have low : number m a n < 2 ^ 64 := by
    rw [← value]
    exact lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) small)
  have wide : v.setWidth 64 = BitVec.ofNat 64 (number m a n) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, value]
  have size : (⟨BitVec.ofNat 64 (number m a n)⟩ : UInt64).toNat = number m a n := by
    rw [UInt64.toNat_ofBitVec, BitVec.toNat_ofNat, Nat.mod_eq_of_lt low]
  simp only [CompactSize.decodeFixedWidth, found, Option.bind_eq_bind, Option.bind_some, value,
    wide]
  by_cases one : least ≤ number m a n
  · simp only [guard, one, ite_true, Option.pure_def, Option.bind_some, Option.filter, size,
      true_and]
    by_cases two : number m a n ≤ sizeLimit <;> simp only [two, decide_true, decide_false,
      ite_true, ite_false, Bool.false_eq_true]
  · simp [guard, one]

private theorem fixed_short (few : t.length < n) {f : UInt64 × List UInt8 → Bool} :
    (CompactSize.decodeFixedWidth n least t).filter f = none := by
  simp [CompactSize.decodeFixedWidth, decode_short few]

/-- A size of two bytes. -/
theorem size_two (enough : 2 ≤ t.length) (copied : Spells a (t.take 2) m) :
    readSize (253 :: t) = if 253 ≤ number m a 2 then
      some (⟨BitVec.ofNat 64 (number m a 2)⟩, t.drop 2) else none := by
  have lt := number_lt m a 2
  refine (fixed (least := 253) enough (by decide) copied).trans ?_
  simp only [and_iff_left (show number m a 2 ≤ sizeLimit by unfold sizeLimit; omega)]

/-- A size of four bytes. -/
theorem size_four (enough : 4 ≤ t.length) (copied : Spells a (t.take 4) m) :
    readSize (254 :: t) = if 65536 ≤ number m a 4 ∧ number m a 4 ≤ sizeLimit then
      some (⟨BitVec.ofNat 64 (number m a 4)⟩, t.drop 4) else none :=
  fixed (least := 2 ^ 16) enough (by decide) copied

/-- A size of eight bytes is above the limit. -/
theorem size_eight : readSize (255 :: t) = none := by
  change (CompactSize.decodeFixedWidth 8 (2 ^ 32) t).filter _ = none
  by_cases few : t.length < 8
  · exact fixed_short few
  · let m : Memory := fun x => (t.getD x.toNat 0).toBitVec
    have copied : Spells 0#64 (t.take 8) m := fun i lt => by
      rw [List.length_take] at lt
      simp only [m, word, BitVec.zero_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), List.getElem_take, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
    refine (fixed (least := 2 ^ 32) (by omega) (by decide) copied).trans (ite_eq_right ?_)
    unfold sizeLimit
    omega

/-- A marker without its number. -/
theorem size_short (few : t.length < 2 ∨ h = 254 ∧ t.length < 4) (mark : h = 253 ∨ h = 254) :
    readSize (h :: t) = none := by
  rcases mark with rfl | rfl
  · exact fixed_short (n := 2) (by simpa using few)
  · exact fixed_short (n := 4) (by simp at few; omega)

end BtcLean.Impl.ISA.RV64.Parse
