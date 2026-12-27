import BtcLean.Impl.ISA.Symbolic.Number
import BtcLean.Impl.ISA.Symbolic.Reads
import BtcLean.Impl.ISA.Symbolic.Shift
import BtcLean.Impl.ISA.Symbolic.Words

/-!
  # Loops over the words of a number

  The arithmetic of 256-bit numbers handles one 32-bit word per step. These
  facts say what a store to one word does to all of them.

  Checked claims:
  * `read_store_word`, `limb_store`: a store changes one word of a number.
  * `total_store`, `total_update`: what the store does to the sum of the words.
  * `carry_step`: one step of an addition or a multiplication with carry.
  * `or_bit`: setting a bit that is not set adds its weight.
  * `limb_changes`: changes elsewhere keep every word.
  * `number_bit`: setting a bit that is not set in one word of a number.
  * `number_quads`: a 256-bit number from its four 64-bit words.
  * `number_same`, `number_word`: a 256-bit number from what its 64-bit words are.
  * `readLE_small`, `number_low`: the lowest words of a small number.
  * `number_not`: what flipping all bits does to a 256-bit number.
-/

namespace BtcLean.Impl.ISA.Symbolic

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)

variable {m heap : Memory} {a v : Word} {i j k : Nat} {rs : List (Word × Nat)}

private theorem apart_words (hi : i < 2 ^ 30) (hj : j < 2 ^ 30) (ne : j ≠ i) :
    Apart (a + BitVec.ofNat 64 (4 * i), 4) (a + BitVec.ofNat 64 (4 * j), 4) := by
  intro x one two
  simp only [Hits, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at one two
  omega

/-- A loaded word of a number. -/
theorem readLE_limb (m : Memory) (a : Word) (i : Nat) :
    readLE m (a + BitVec.ofNat 64 (4 * i)) 4 = BitVec.ofNat 64 (limb m a i) := by
  rw [limb, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A loaded word after a store to word `i`. -/
theorem read_store_word (m : Memory) (a v : Word) (hi : i < 2 ^ 30) (hj : j < 2 ^ 30) :
    readLE (storeLE 4 m (a + BitVec.ofNat 64 (4 * i)) v) (a + BitVec.ofNat 64 (4 * j)) 4 =
      if j = i then (v.setWidth 32).setWidth 64 else readLE m (a + BitVec.ofNat 64 (4 * j)) 4 := by
  split_ifs with h
  · subst h
    exact read_four ..
  · exact read_miss (apart_words hi hj h) ..

/-- A store to word `i` changes only this word. -/
theorem limb_store (m : Memory) (a v : Word) (hi : i < 2 ^ 30) (hj : j < 2 ^ 30) :
    limb (storeLE 4 m (a + BitVec.ofNat 64 (4 * i)) v) a j =
      if j = i then v.toNat % 2 ^ 32 else limb m a j := by
  rw [limb, read_store_word m a v hi hj]
  split_ifs
  · rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    omega
  · rfl

/-- A store to word `i` keeps the sum of the words below. -/
theorem total_store (m : Memory) (a v : Word) (hi : i < 2 ^ 30) (le : k ≤ i) :
    total (limb (storeLE 4 m (a + BitVec.ofNat 64 (4 * i)) v) a) k = total (limb m a) k :=
  total_congr fun j lt => by
    rw [limb_store m a v hi (by omega), ite_eq_right (by omega)]

/-- Changes elsewhere keep a word. -/
theorem limb_changes (c : Changes rs m heap)
    (h : Clear rs (a + BitVec.ofNat 64 (4 * i)) 4) : limb heap a i = limb m a i := by
  rw [limb, limb, read_changes c h]

/-- A new word `i` changes the sum by the difference of the two words. -/
theorem total_update (m : Memory) (a v : Word) (lt : i < k) (hk : k < 2 ^ 30) :
    total (limb (storeLE 4 m (a + BitVec.ofNat 64 (4 * i)) v) a) k + limb m a i * 2 ^ (32 * i) =
      total (limb m a) k + v.toNat % 2 ^ 32 * 2 ^ (32 * i) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [total, total]
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
    · rw [limb_store m a v (by omega) (by omega), ite_eq_right (by omega)]
      have := ih lt (by omega)
      omega
    · rw [total_store m a v (by omega) le_rfl, limb_store m a v (by omega) (by omega),
        ite_eq_left rfl]
      omega

/-- One step of an addition with carry. `v` is the exact sum so far, `x` the sum of the
next words, `t` the written part and `c` the carry. -/
theorem carry_step {t c x v i : Nat} (done : t + c * 2 ^ (32 * i) = v) :
    t + (c + x) % 2 ^ 32 * 2 ^ (32 * i) + (c + x) / 2 ^ 32 * 2 ^ (32 * (i + 1)) =
      v + x * 2 ^ (32 * i) := by
  have pow : 2 ^ (32 * (i + 1)) = 2 ^ 32 * 2 ^ (32 * i) := by rw [← pow_add]; congr 1; omega
  have split := Nat.div_add_mod (c + x) (2 ^ 32)
  have right : v + x * 2 ^ (32 * i) = t + (c + x) * 2 ^ (32 * i) := by rw [← done]; ring
  rw [pow, right]
  generalize (c + x) / 2 ^ 32 = up at *
  generalize (c + x) % 2 ^ 32 = low at *
  rw [← split]
  ring

/-- Setting a bit that is not set. -/
theorem or_bit {x t : Nat} (h : x / 2 ^ t % 2 = 0) : x ||| 2 ^ t = x + 2 ^ t := by
  have low : x % 2 ^ t < 2 ^ t := Nat.mod_lt _ (by positivity)
  have split := Nat.div_add_mod x (2 ^ t)
  obtain ⟨y, hy⟩ : ∃ y, x / 2 ^ t = 2 * y := ⟨x / 2 ^ t / 2, by omega⟩
  have e : x = 2 ^ (t + 1) * y + x % 2 ^ t := by rw [pow_succ, Nat.mul_assoc, ← hy, split]
  have small : x % 2 ^ t + 2 ^ t < 2 ^ (t + 1) := by rw [pow_succ]; omega
  rw [e, Nat.two_pow_add_eq_or_of_lt (by omega), Nat.or_assoc, Nat.or_two_pow_eq_add_of_lt low,
    ← Nat.two_pow_add_eq_or_of_lt small, ← Nat.two_pow_add_eq_or_of_lt (by omega), Nat.add_assoc]

/-- Setting the bit `s` of a number that has no bit up to `s`. -/
theorem number_bit (few : s < 256) (clean : number m a 32 % 2 ^ (s + 1) = 0)
    (set : v.toNat % 2 ^ 32 = limb m a (s / 32) ||| 2 ^ (s % 32)) :
    number (storeLE 4 m (a + BitVec.ofNat 64 (4 * (s / 32))) v) a 32 =
      number m a 32 + 2 ^ s := by
  have words := number_words m a 8
  have free : limb m a (s / 32) / 2 ^ (s % 32) % 2 = 0 := by
    have bit := total_testBit (n := 8) (fun i _ => limb_lt m a i) s
    have none := congrArg (Nat.testBit · s) clean
    simp only [Nat.testBit_mod_two_pow, Nat.zero_testBit, Nat.lt_succ_self, decide_true,
      Bool.true_and] at none
    rw [← words, none, decide_eq_true (by omega : s < 32 * 8), Bool.true_and,
      Nat.testBit_eq_decide_div_mod_eq] at bit
    have := of_decide_eq_false bit.symm
    omega
  have update := total_update m a v (by omega : s / 32 < 8) (by decide)
  rw [set, or_bit free, Nat.add_mul, ← pow_add, Nat.mod_add_div, ← words, ← number_words _ _ 8,
    show 4 * 8 = 32 from rfl] at update
  omega

/-- A 256-bit number from its four 64-bit words. -/
theorem number_quads (m : Memory) (a : Word) :
    number m a 32 = (readLE m a 8).toNat + 2 ^ 64 * ((readLE m (a + 8#64) 8).toNat +
      2 ^ 64 * ((readLE m (a + 16#64) 8).toNat + 2 ^ 64 * (readLE m (a + 24#64) 8).toNat)) := by
  rw [show 32 = 8 + (8 + (8 + 8)) from rfl, number_split, number_split, number_split,
    BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
  simp only [readLE_toNat _ _ (le_refl 8)]
  rfl

/-- Equal 64-bit words give equal numbers. -/
theorem number_same {b : Word} (one : readLE heap b 8 = readLE m a 8)
    (two : readLE heap (b + 8#64) 8 = readLE m (a + 8#64) 8)
    (three : readLE heap (b + 16#64) 8 = readLE m (a + 16#64) 8)
    (four : readLE heap (b + 24#64) 8 = readLE m (a + 24#64) 8) :
    number heap b 32 = number m a 32 := by
  rw [number_quads, number_quads, one, two, three, four]

/-- A number with one 64-bit word that is not zero. -/
theorem number_word {n : Nat} (small : n < 2 ^ 64) (one : readLE m a 8 = BitVec.ofNat 64 n)
    (two : readLE m (a + 8#64) 8 = 0#64) (three : readLE m (a + 16#64) 8 = 0#64)
    (four : readLE m (a + 24#64) 8 = 0#64) : number m a 32 = n := by
  rw [number_quads, one, two, three, four, toNat_small small]
  change n + 2 ^ 64 * (0 + 2 ^ 64 * (0 + 2 ^ 64 * 0)) = n
  omega

/-- The lowest 64-bit word of a small number is the number. -/
theorem readLE_small (h : number m a 32 < 2 ^ 64) :
    readLE m a 8 = BitVec.ofNat 64 (number m a 32) := by
  have quads := number_quads m a
  apply BitVec.eq_of_toNat_eq
  rw [toNat_small h]
  omega

/-- The two lowest 32-bit words of a small number. -/
theorem number_low (h : number m a 32 < 2 ^ 32) : readLE m a 4 = BitVec.ofNat 64 (number m a 32) ∧
    readLE m (a + 4#64) 4 = 0#64 := by
  have words : number m a 32 = (readLE m a 4).toNat + 2 ^ 32 * ((readLE m (a + 4#64) 4).toNat +
      2 ^ 32 * number m (a + 8#64) 24) := by
    rw [show 32 = 4 + (4 + 24) from rfl, number_split, number_split, BitVec.add_assoc]
    simp only [readLE_toNat _ _ (show 4 ≤ 8 by decide)]
    rfl
  constructor <;> apply BitVec.eq_of_toNat_eq
  · rw [toNat_small (by omega)]
    omega
  · change _ = 0
    omega

private theorem toNat_not (x : Word) :
    (x ^^^ 18446744073709551615#64).toNat + x.toNat = 2 ^ 64 - 1 := by
  have := x.isLt
  rw [show 18446744073709551615#64 = BitVec.allOnes 64 from rfl, BitVec.xor_allOnes,
    BitVec.toNat_not]
  omega

/-- A number and the number with all bits flipped add up to all ones. -/
theorem number_not {b : Word} (one : readLE heap b 8 = readLE m a 8 ^^^ 18446744073709551615#64)
    (two : readLE heap (b + 8#64) 8 = readLE m (a + 8#64) 8 ^^^ 18446744073709551615#64)
    (three : readLE heap (b + 16#64) 8 = readLE m (a + 16#64) 8 ^^^ 18446744073709551615#64)
    (four : readLE heap (b + 24#64) 8 = readLE m (a + 24#64) 8 ^^^ 18446744073709551615#64) :
    number heap b 32 + number m a 32 + 1 = 2 ^ 256 := by
  rw [number_quads, number_quads, one, two, three, four]
  have h1 := toNat_not (readLE m a 8)
  have h2 := toNat_not (readLE m (a + 8#64) 8)
  have h3 := toNat_not (readLE m (a + 16#64) 8)
  have h4 := toNat_not (readLE m (a + 24#64) 8)
  omega

end BtcLean.Impl.ISA.Symbolic
