import BtcLean.Impl.ISA.RV64.Chain.UintBits
import BtcLean.Impl.ISA.RV64.Chain.UintShl
import BtcLean.Impl.ISA.RV64.Chain.UintShr

/-!
  # The division of 256-bit numbers in Core on RV64

  The function aligns a copy of the divisor with a copy of the dividend. Then
  it goes down one bit at a time. It subtracts the shifted divisor where it
  fits and sets the bit of the quotient.

  Checked claims:
  * `leads_uintDiv`: for a divisor that is not zero the function writes the
    quotient.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {cell : Word} {m : Memory} {r : Nat → Word}
  {u : Nat → Word} {heap : Memory} {i j s c : Nat} {post : State → Prop}

/-- What the frame of the function holds. -/
private structure Frame (cell : Word) (r : Nat → Word) (m heap : Memory) : Prop where
  s1 : readLE heap (r 2 - 8#64) 8 = r 1
  s8 : readLE heap (r 2 - 16#64) 8 = r 8
  s9 : readLE heap (r 2 - 24#64) 8 = r 9
  s18 : readLE heap (r 2 - 32#64) 8 = r 18
  s19 : readLE heap (r 2 - 40#64) 8 = r 19
  s20 : readLE heap (r 2 - 48#64) 8 = r 20
  s21 : readLE heap (r 2 - 56#64) 8 = r 21
  s22 : readLE heap (r 2 - 64#64) 8 = r 22
  s23 : readLE heap (r 2 - 72#64) 8 = r 23
  s24 : readLE heap (r 2 - 80#64) 8 = r 24
  s25 : readLE heap (r 2 - 88#64) 8 = r 25
  s26 : readLE heap (r 2 - 96#64) 8 = r 26
  sg : readLE heap (r 2 - 104#64) 8 = readLE m cell 8
  changes : Changes [(r 10, 32), (r 2 - 4400#64, 4400)] m heap

/-- The registers of the main loop for the bit `s`. -/
private structure Regs (cell : Word) (r : Nat → Word) (s : Word) (u : Nat → Word) : Prop where
  u2 : u 2 = r 2 - 208#64
  u8 : u 8 = r 10
  u9 : u 9 = r 2 - 104#64
  u18 : u 18 = 18446744073709551615#64
  u19 : u 19 = r 2 - 172#64
  u20 : u 20 = cell
  u21 : u 21 = 1#64
  u22 : u 22 = r 2 - 200#64
  u23 : u 23 = s
  u24 : u 24 = r 2 - 168#64
  u25 : u 25 = r 2 - 136#64
  u26 : u 26 = r 2 - 136#64
  kept : Keeps [3, 4, 27] u r

section
variable (host : Host p lib cell m)
  (stack : Owned p.readable p.writable 16 (r 2 - 4400#64, 4400))
  (num : Owned p.readable p.writable 4 (r 10, 32)) (gap : Apart (r 2 - 4400#64, 4400) (r 10, 32))
  (code : Linked p CoreUintRV64.image heap)

section Compare
include host stack code

set_option maxRecDepth 65536 in
/-- The comparison of the dividend at `r 2 - 168` with the divisor at `r 2 - 200`. -/
private theorem compare {s : Word} (regs : Regs cell r s u)
    (u11 : u 11 = r 2 - 168#64) (u14 : u 14 = r 2 - 200#64 + BitVec.ofNat 64 (4 * j))
    (u15 : u 15 = r 2 - 196#64 + BitVec.ofNat 64 (4 * j)) (lt : j < 8)
    (same : ∀ i, j < i → i < 8 →
      limb heap (r 2 - 168#64) i = limb heap (r 2 - 200#64) i)
    (less : ∀ u, Regs cell r s u → number heap (r 2 - 168#64) 32 < number heap (r 2 - 200#64) 32 →
      Leads p lib ⟨coreRV64UintDivBase + 338#64, u, heap⟩ post)
    (more : ∀ u, Regs cell r s u → u 11 = r 2 - 168#64 →
      number heap (r 2 - 200#64) 32 ≤ number heap (r 2 - 168#64) 32 →
      Leads p lib ⟨coreRV64UintDivBase + 234#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64UintDivBase + 214#64, u, heap⟩ post := by
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover⟩ := host
  induction j using Nat.strong_induction_on generalizing u with
  | _ j ih =>
    obtain ⟨u2, u8, u9, u18, u19, u20, u21, u22, u23, u24, u25, u26, kept⟩ := regs
    have code' := code .uintDiv
    have small := limb_lt heap (r 2 - 168#64)
    have small' := limb_lt heap (r 2 - 200#64)
    rv_run code'
    rw [far_base _ _ (b := 168) rfl, near_base _ _ (b := 200) rfl, readLE_limb, readLE_limb]
    simp only [narrow_ofNat, signed_lt, toNat_small32 (small j), toNat_small32 (small' j)]
    refine leads_branch (fun h => ?_) fun h => ?_
    · refine less _ (by constructor <;> rv_fact) ?_
      rw [number_words _ _ 8, number_words _ _ 8]
      exact total_order (fun i _ => small i) lt h same
    · rv_run code'
      rw [← sub_literal _ (b := 168) (c := 18446744073709551448) rfl,
        ← sub_literal _ (b := 200) (c := 18446744073709551416) rfl]
      simp only [signed_lt, toNat_small32 (small j), toNat_small32 (small' j)]
      refine leads_branch (fun h => ?_) fun h => ?_
      · refine more _ (by constructor <;> rv_fact) (by rv_fact) (Nat.le_of_lt ?_)
        rw [number_words _ _ 8, number_words _ _ 8]
        exact total_order (fun i _ => small' i) lt h fun i one two => (same i one two).symm
      · have same' : ∀ i, j ≤ i → i < 8 →
            limb heap (r 2 - 168#64) i = limb heap (r 2 - 200#64) i := fun i one two => by
          rcases Nat.lt_or_eq_of_le one with one | rfl
          · exact same i one two
          · omega
        cases j with
        | zero =>
          rv_run code' 234
          refine more _ (by constructor <;> rv_fact) (by rv_fact) (Nat.le_of_eq ?_)
          rw [number_words _ _ 8, number_words _ _ 8]
          exact total_congr fun i lt => (same' i (Nat.zero_le i) lt).symm
        | succ n =>
          rv_run code'
          rw [down_four, ite_eq_right (far_ne _ (by omega))]
          exact ih n (Nat.lt_succ_self n) (by constructor <;> rv_fact) (by rv_fact) (by rv_fact)
            (by rv_fact) (by omega) fun i one two => same' i one two

end Compare

/-- A full word that becomes zero passes a carry to the next word. -/
private theorem carry_out {a b p q w t : Nat} (update : a + w * p = b + 0 * p)
    (value : b + p = t) (full : w + 1 = 2 ^ 32) (next : q = 2 ^ 32 * p) : a + q = t := by
  rw [next, ← full, Nat.add_mul]
  omega

/-- A carry out of the last word wraps around. -/
private theorem wrapped {a t : Nat} (sum : a + 2 ^ (32 * (7 + 1)) = t) (fits : a < 2 ^ 256) :
    a = t % 2 ^ 256 := by
  rw [← sum, show 32 * (7 + 1) = 256 from rfl]
  generalize 2 ^ 256 = q at *
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt fits]

section Increment
include host stack code

set_option maxRecDepth 65536 in
/-- The increment of the number at `r 2 - 136`. -/
private theorem increment {s : Word} {start : Memory} {t : Nat} (regs : Regs cell r s u)
    (u11 : u 11 = r 2 - 168#64) (u13 : u 13 = r 2 - 136#64)
    (u15 : u 15 = r 2 - 136#64 + BitVec.ofNat 64 (4 * i)) (lt : i < 8)
    (changes : Changes [(r 2 - 136#64, 32)] start heap)
    (value : number heap (r 2 - 136#64) 32 + 2 ^ (32 * i) = t + 1)
    (more : ∀ u heap, Linked p CoreUintRV64.image heap → Regs cell r s u → u 11 = r 2 - 168#64 →
      u 13 = r 2 - 136#64 → Changes [(r 2 - 136#64, 32)] start heap →
      number heap (r 2 - 136#64) 32 = (t + 1) % 2 ^ 256 →
      Leads p lib ⟨coreRV64UintDivBase + 292#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64UintDivBase + 276#64, u, heap⟩ post := by
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover⟩ := host
  induction h : 8 - i generalizing i u heap with
  | zero => omega
  | succ n ih =>
    obtain ⟨u2, u8, u9, u18, u19, u20, u21, u22, u23, u24, u25, u26, kept⟩ := regs
    have code' := code .uintDiv
    have small := limb_lt heap (r 2 - 136#64) i
    rv_run code'
    have load : readLE heap (r 2 + (18446744073709551480#64 + BitVec.ofNat 64 (4 * i))) 4 =
        BitVec.ofNat 64 (limb heap (r 2 - 136#64) i) := by
      rw [near_base _ _ (b := 136) rfl, readLE_limb]
    rw [load, word_incr] at code ⊢
    have update := total_update heap (r 2 - 136#64)
      ((BitVec.ofNat 32 (limb heap (r 2 - 136#64) i + 1)).signExtend 64) lt (by decide : 8 < 2 ^ 30)
    rw [signed_mod, BitVec.toNat_ofNat, ← number_words _ _ 8, ← number_words _ _ 8,
      show 4 * 8 = 32 from rfl, ← near_base _ _ (a := 18446744073709551480) (b := 136) rfl]
      at update
    clear load
    generalize limb heap (r 2 - 136#64) i = w at small code update ⊢
    have fits := number_lt (storeLE 4 heap (r 2 + (18446744073709551480#64 +
      BitVec.ofNat 64 (4 * i))) ((BitVec.ofNat 32 (w + 1)).signExtend 64)) (r 2 - 136#64) 32
    rw [show 256 ^ 32 = 2 ^ 256 by norm_num] at fits
    simp only [word_zero]
    refine leads_branch (fun h => ?_) fun h => ?_
    · rw [h] at update
      have carried := carry_out update value (by omega : w + 1 = 2 ^ 32)
        (by rw [← pow_add]; congr 1; omega : 2 ^ (32 * (i + 1)) = 2 ^ 32 * 2 ^ (32 * i))
      have code' := code .uintDiv
      rv_run code'
      by_cases last : i = 7
      · subst last
        rw [ite_eq_left (by simp)]
        refine more _ _ code (by constructor <;> rv_fact) (by rv_fact) (by rv_fact) (by region) ?_
        exact wrapped carried fits
      · rw [step_up, ite_eq_right (far_ne _ (by omega))]
        exact ih (i := i + 1) code (by constructor <;> rv_fact) (by rv_fact) (by rv_fact)
          (by rv_fact) (by omega) (by region) carried (by omega)
    · refine more _ _ code (by constructor <;> rv_fact) (by rv_fact) (by rv_fact) (by region) ?_
      rw [Nat.mod_eq_of_lt (by omega : w + 1 < 2 ^ 32), Nat.add_mul] at update
      rw [Nat.mod_eq_of_lt (by omega)]
      omega

end Increment

/-- The words below `i` hold the sum and `c` is the carry. -/
private def Added (r : Nat → Word) (start heap : Memory) (i c : Nat) : Prop :=
  total (limb heap (r 2 - 168#64)) i + c * 2 ^ (32 * i) =
    total (limb start (r 2 - 168#64)) i + total (limb start (r 2 - 136#64)) i

section Add
include host stack code

set_option maxRecDepth 65536 in
/-- The addition of the number at `r 2 - 136` to the one at `r 2 - 168`. -/
private theorem add {s : Word} {start : Memory} (regs : Regs cell r s u)
    (u11 : u 11 = r 2 - 168#64 + BitVec.ofNat 64 (4 * i))
    (u13 : u 13 = r 2 - 136#64 + BitVec.ofNat 64 (4 * i))
    (u15 : u 15 = BitVec.ofNat 64 c) (few : c < 2 ^ 32) (lt : i < 8)
    (changes : Changes [(r 2 - 168#64, 32)] start heap)
    (rest : ∀ j, i ≤ j → j < 8 → limb heap (r 2 - 168#64) j = limb start (r 2 - 168#64) j)
    (done : Added r start heap i c)
    (more : ∀ u heap, Linked p CoreUintRV64.image heap → Regs cell r s u →
      Changes [(r 2 - 168#64, 32)] start heap →
      number heap (r 2 - 168#64) 32 =
        (number start (r 2 - 168#64) 32 + number start (r 2 - 136#64) 32) % 2 ^ 256 →
      Leads p lib ⟨coreRV64UintDivBase + 320#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64UintDivBase + 294#64, u, heap⟩ post := by
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover⟩ := host
  induction h : 8 - i generalizing i c u heap with
  | zero => omega
  | succ n ih =>
    obtain ⟨u2, u8, u9, u18, u19, u20, u21, u22, u23, u24, u25, u26, kept⟩ := regs
    have code' := code .uintDiv
    rv_run code'
    have one : readLE heap (r 2 + (18446744073709551448#64 + BitVec.ofNat 64 (4 * i))) 4 =
        BitVec.ofNat 64 (limb start (r 2 - 168#64) i) := by
      rw [near_base _ _ (b := 168) rfl, readLE_limb, rest i le_rfl lt]
    have two : readLE start (r 2 + (18446744073709551480#64 + BitVec.ofNat 64 (4 * i))) 4 =
        BitVec.ofNat 64 (limb start (r 2 - 136#64) i) := by
      rw [near_base _ _ (b := 136) rfl, readLE_limb]
    rw [one, two, ← BitVec.ofNat_add (limb start (r 2 - 168#64) i), ← BitVec.ofNat_add c]
      at code ⊢
    have small := limb_lt start (r 2 - 168#64) i
    have small' := limb_lt start (r 2 - 136#64) i
    have place := near_base (r 2) (BitVec.ofNat 64 (4 * i)) (a := 18446744073709551448)
      (b := 168) rfl
    have sum := carry_step (x := limb start (r 2 - 168#64) i + limb start (r 2 - 136#64) i) done
    have added : Added r start (storeLE 4 heap (r 2 + (18446744073709551448#64 +
        BitVec.ofNat 64 (4 * i))) (BitVec.ofNat 64 (c + (limb start (r 2 - 168#64) i +
          limb start (r 2 - 136#64) i)))) (i + 1)
        ((c + (limb start (r 2 - 168#64) i + limb start (r 2 - 136#64) i)) / 2 ^ 32) := by
      rw [Added, total, total, total, place, total_store _ _ _ (by omega) le_rfl,
        limb_store _ _ _ (by omega) (by omega), ite_eq_left rfl, toNat_small (by omega), sum]
      ring
    have rest' : ∀ j, i + 1 ≤ j → j < 8 → limb (storeLE 4 heap (r 2 + (18446744073709551448#64 +
        BitVec.ofNat 64 (4 * i))) (BitVec.ofNat 64 (c + (limb start (r 2 - 168#64) i +
          limb start (r 2 - 136#64) i)))) (r 2 - 168#64) j = limb start (r 2 - 168#64) j := by
      intro j le lt
      rw [place, limb_store _ _ _ (by omega) (by omega), ite_eq_right (by omega)]
      exact rest j (by omega) lt
    rw [step_up, upper_half (by omega)]
    clear one two sum place
    have low : (c + (limb start (r 2 - 168#64) i + limb start (r 2 - 136#64) i)) / 2 ^ 32 <
        2 ^ 32 := by omega
    generalize limb start (r 2 - 168#64) i + limb start (r 2 - 136#64) i = x at *
    by_cases last : i = 7
    · subst last
      rw [ite_eq_left (by simp)]
      refine more _ _ code (by constructor <;> rv_fact) (by region) ?_
      rw [number_words _ _ 8, number_words _ _ 8, number_words _ _ 8, ← added,
        show 32 * (7 + 1) = 256 from rfl, Nat.add_mul_mod_self_right]
      exact (Nat.mod_eq_of_lt (total_lt fun i _ => limb_lt _ _ _)).symm
    · rw [ite_eq_right (far_ne _ (by omega)).symm]
      exact ih (i := i + 1) code (by constructor <;> rv_fact) (by rv_fact) (by rv_fact)
        (by rv_fact) low (by omega) (by region) rest' added (by omega)

end Add

/-- Adding the negated number subtracts. -/
private theorem difference {a b : Nat} (le : b ≤ a) (fits : a < 256 ^ 32) :
    (a + (2 ^ 256 - 1 - b + 1) % 2 ^ 256) % 2 ^ 256 = a - b := by
  rw [show 256 ^ 32 = 2 ^ 256 by norm_num] at fits
  omega

section Subtract
include host stack code

set_option maxRecDepth 65536 in
/-- The subtraction of the divisor at `r 2 - 200` from the dividend at `r 2 - 168`. -/
private theorem subtract {s : Word} (regs : Regs cell r s u) (u11 : u 11 = r 2 - 168#64)
    (le : number heap (r 2 - 200#64) 32 ≤ number heap (r 2 - 168#64) 32)
    (more : ∀ u next, Linked p CoreUintRV64.image next → Regs cell r s u →
      Changes [(r 2 - 168#64, 64)] heap next →
      number next (r 2 - 168#64) 32 =
        number heap (r 2 - 168#64) 32 - number heap (r 2 - 200#64) 32 →
      Leads p lib ⟨coreRV64UintDivBase + 320#64, u, next⟩ post) :
    Leads p lib ⟨coreRV64UintDivBase + 234#64, u, heap⟩ post := by
  have negate := fun u heap => @increment p lib cell m r u heap 0 post host stack
  have sum := fun u heap => @add p lib cell m r u heap 0 0 post host stack
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover⟩ := host
  obtain ⟨u2, u8, u9, u18, u19, u20, u21, u22, u23, u24, u25, u26, kept⟩ := regs
  have code' := code .uintDiv
  rv_run code' 256
  iterate 3
    rv_run code'
    rw [ite_eq_right (by simp)]
  rv_run code'
  rv_run code' 276
  suffices rest : ∀ u mid, Linked p CoreUintRV64.image mid → Regs cell r s u →
      u 11 = r 2 - 168#64 → u 13 = r 2 - 136#64 → u 15 = r 2 - 136#64 →
      Changes [(r 2 - 136#64, 32)] heap mid →
      number mid (r 2 - 136#64) 32 + number heap (r 2 - 200#64) 32 + 1 = 2 ^ 256 →
      Leads p lib ⟨coreRV64UintDivBase + 276#64, u, mid⟩ post from
    rest _ _ code (by constructor <;> rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by region)
      (number_not (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact))
  clear code code'
  intro u mid code regs u11 u13 u15 changes flipped
  refine negate u mid (start := mid) (t := 2 ^ 256 - 1 - number heap (r 2 - 200#64) 32) code regs
    u11 u13 (by rv_fact) (by decide) Changes.refl (by omega) ?_
  clear code regs u11 u13 u15
  intro u neg code regs u11 u13 flips value
  have dividend : number neg (r 2 - 168#64) 32 = number heap (r 2 - 168#64) 32 :=
    (number_changes flips (by region)).trans (number_changes changes (by region))
  obtain ⟨u2, u8, u9, u18, u19, u20, u21, u22, u23, u24, u25, u26, kept⟩ := regs
  have code' := code .uintDiv
  rv_run code' 294
  refine sum _ neg code (start := neg) (by constructor <;> rv_fact) (by rv_fact) (by rv_fact)
    (by rv_fact) (by decide) (by decide) Changes.refl (fun _ _ _ => rfl) (by simp [Added, total])
    fun u last code regs adds result => more u last code regs (by region) ?_
  rw [result, dividend, value]
  have fits := number_lt heap (r 2 - 168#64) 32
  exact difference le fits

end Subtract

section Mark
include host num code

set_option maxRecDepth 65536 in
/-- The function sets the bit `s` of the quotient. -/
private theorem mark (regs : Regs cell r (BitVec.ofNat 64 s) u) (few : s < 256)
    (clean : number heap (r 10) 32 % 2 ^ (s + 1) = 0)
    (more : ∀ u next, Linked p CoreUintRV64.image next → Regs cell r (BitVec.ofNat 64 s) u →
      Changes [(r 10, 32)] heap next →
      number next (r 10) 32 = number heap (r 10) 32 + 2 ^ s →
      Leads p lib ⟨coreRV64UintDivBase + 338#64, u, next⟩ post) :
    Leads p lib ⟨coreRV64UintDivBase + 320#64, u, heap⟩ post := by
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover⟩ := host
  obtain ⟨u2, u8, u9, u18, u19, u20, u21, u22, u23, u24, u25, u26, kept⟩ := regs
  have code' := code .uintDiv
  rv_run code' 328
  have place : (BitVec.ofNat 64 s).sshiftRight 5 <<< 2 + r 10 =
      r 10 + BitVec.ofNat 64 (4 * (s / 32)) := by
    rw [whole_words (by omega), shift_two, BitVec.add_comm]
  have amount : (BitVec.ofNat 64 s &&& 31#64).toNat = s % 32 := by
    rw [bit_index, narrow_ofNat, toNat_small32 (by omega), toNat_small (by omega)]
  have lt : s / 32 < 8 := by omega
  rw [place]
  rv_run code' 338
  rw [readLE_limb, narrow_ofNat, amount, ← BitVec.signExtend_or] at code ⊢
  refine more _ _ code (by constructor <;> rv_fact) (by region) (number_bit few clean ?_)
  rw [signed_mod, BitVec.toNat_or, toNat_small32 (limb_lt _ _ _), BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq]
  congr 1
  rw [show (1#32).toNat = 1 from rfl, Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))

end Mark

/-- What the numbers in memory say about `n / d`. The divisor is shifted by
`s`, and the bits from `t` on are done. -/
private structure Held (r : Nat → Word) (heap : Memory) (d n s t : Nat) : Prop where
  divisor : number heap (r 2 - 200#64) 32 = d * 2 ^ s
  whole : n = number heap (r 10) 32 * d + number heap (r 2 - 168#64) 32
  rest : number heap (r 2 - 168#64) 32 < d * 2 ^ t
  clean : number heap (r 10) 32 % 2 ^ t = 0

/-- The state in front of the epilogue. -/
private structure Exit (p : Permissions) (cell : Word) (r : Nat → Word) (m : Memory) (n d : Nat)
    (u : Nat → Word) (heap : Memory) : Prop where
  code : Linked p CoreUintRV64.image heap
  u2 : u 2 = r 2 - 208#64
  u8 : u 8 = r 10
  u20 : u 20 = cell
  kept : Keeps [3, 4, 27] u r
  frame : Frame cell r m heap
  value : number heap (r 10) 32 = n / d

/-- A number without bits below `s + 1` has none below `s`. -/
private theorem fewer {q : Nat} (h : q % 2 ^ (s + 1) = 0) : q % 2 ^ s = 0 :=
  Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow 2 (Nat.le_succ s)).trans (Nat.dvd_of_mod_eq_zero h))

/-- The numbers after a subtraction. -/
private theorem taken {q d n k : Nat} (le : d * 2 ^ s ≤ k) (whole : n = q * d + k) :
    n = (q + 2 ^ s) * d + (k - d * 2 ^ s) := by
  rw [whole, Nat.add_mul, Nat.mul_comm (2 ^ s)]
  omega

/-- A small number is not the word of ones. -/
private theorem not_full {k : Nat} (few : k < 2 ^ 32) :
    BitVec.ofNat 64 k ≠ 18446744073709551615#64 := by
  intro same
  have := (ofNat_same (by omega) (by decide)).mp same
  omega

section Bits
include stack num gap

set_option maxRecDepth 65536 in
/-- The function goes down one bit. -/
private theorem next {d n : Nat} (host : Host p lib cell m)
    (code : Linked p CoreUintRV64.image heap) (regs : Regs cell r (BitVec.ofNat 64 s) u)
    (frame : Frame cell r m heap) (few : s < 256) (held : Held r heap d n s s)
    (exit : ∀ u heap, Exit p cell r m n d u heap →
      Leads p lib ⟨coreRV64UintDivBase + 138#64, u, heap⟩ post)
    (again : ∀ k u heap, s = k + 1 → Linked p CoreUintRV64.image heap →
      Regs cell r (BitVec.ofNat 64 k) u → Frame cell r m heap → Held r heap d n k (k + 1) →
      Leads p lib ⟨coreRV64UintDivBase + 208#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64UintDivBase + 338#64, u, heap⟩ post := by
  obtain ⟨u2, u8, u9, u18, u19, u20, u21, u22, u23, u24, u25, u26, kept⟩ := regs
  obtain ⟨divisor, whole, rest, clean⟩ := held
  obtain ⟨s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, sg, written⟩ := frame
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover, null⟩ := host
  have host : Host p lib cell heap :=
    ⟨slot, slotFixed, by rv_fact, guard, guardFixed, keep, cover, null⟩
  have code' := code .uintDiv
  rv_run code'
  rv_call leads_uintShr host code with q next changes ⟨result, shifted⟩
  have low : number next (r 2 - 168#64) 32 = number heap (r 2 - 168#64) 32 :=
    number_changes changes (by region)
  have quotient : number next (r 10) 32 = number heap (r 10) 32 :=
    number_changes changes (by region)
  have frame : Frame cell r m next := by constructor <;> rv_fact
  rw [← sub_literal _ (b := 200) (c := 18446744073709551416) rfl, divisor,
    show (BitVec.setWidth 32 1#64).toNat = 1 from rfl, Nat.pow_one] at shifted
  have code' := code .uintDiv
  cases s with
  | zero =>
    rv_run code'
    rv_run code' 138
    refine exit _ _ ⟨code, by rv_fact, by rv_fact, by rv_fact, by rv_fact, frame, ?_⟩
    rw [quotient, whole, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega),
      Nat.add_zero]
  | succ k =>
    rv_run code'
    rw [count_down (by omega), ite_eq_right (not_full (by omega))]
    refine again k _ _ rfl code ?_ frame ⟨?_, ?_, ?_, ?_⟩
    · constructor
      case u23 =>
        rv_fact
        exact count_down (by omega)
      all_goals rv_fact
    · rw [shifted, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide)]
    · rw [quotient, low, whole]
    · rw [low]
      exact rest
    · rw [quotient]
      exact clean

set_option maxRecDepth 65536 in
/-- The main loop from bit `s` on. -/
private theorem bits {d n : Nat} (host : Host p lib cell m)
    (code : Linked p CoreUintRV64.image heap) (regs : Regs cell r (BitVec.ofNat 64 s) u)
    (frame : Frame cell r m heap) (few : s < 256) (held : Held r heap d n s (s + 1))
    (exit : ∀ u heap, Exit p cell r m n d u heap →
      Leads p lib ⟨coreRV64UintDivBase + 138#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64UintDivBase + 208#64, u, heap⟩ post := by
  induction s using Nat.strong_induction_on generalizing u heap with
  | _ s ih =>
    have order := fun u => @compare p lib cell m r u heap 7 post host stack code
      (BitVec.ofNat 64 s)
    have minus := fun u => @subtract p lib cell m r u heap post host stack code
      (BitVec.ofNat 64 s)
    have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover, null⟩ := host
    obtain ⟨u2, u8, u9, u18, u19, u20, u21, u22, u23, u24, u25, u26, kept⟩ := regs
    obtain ⟨divisor, whole, rest, clean⟩ := held
    have code' := code .uintDiv
    rv_run code' 214
    refine order _ (by constructor <;> rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by decide)
      (fun i one two => by omega) ?_ ?_
    · intro u regs less
      rw [divisor] at less
      exact next stack num gap host code regs frame few ⟨divisor, whole, less, fewer clean⟩ exit
        fun k u heap eq code regs frame held =>
          ih k (by omega) code regs frame (by omega) held
    · intro u regs u11 le
      refine minus _ regs u11 le fun u mid code regs changes value => ?_
      have quotient : number mid (r 10) 32 = number heap (r 10) 32 :=
        number_changes changes (by region)
      have same : number mid (r 2 - 200#64) 32 = number heap (r 2 - 200#64) 32 :=
        number_changes changes (by region)
      refine mark host num code regs few (by rwa [quotient])
        fun u last code regs changes' value' => ?_
      have low : number last (r 2 - 168#64) 32 = number mid (r 2 - 168#64) 32 :=
        number_changes changes' (by region)
      have same' : number last (r 2 - 200#64) 32 = number mid (r 2 - 200#64) 32 :=
        number_changes changes' (by region)
      obtain ⟨s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, sg, written⟩ := frame
      rw [divisor] at le value
      refine next stack num gap host code regs (by constructor <;> rv_fact) few
        ⟨?_, ?_, ?_, ?_⟩ exit fun k u heap eq code regs frame held =>
          ih k (by omega) code regs frame (by omega) held
      · rw [same', same, divisor]
      · rw [value', quotient, low, value]
        exact taken le whole
      · rw [low, value]
        rw [Nat.pow_succ, ← Nat.mul_assoc] at rest
        omega
      · rw [value', quotient, Nat.add_mod_right]
        exact fewer clean

end Bits

/-- The shifted divisor fits, and the dividend is less than twice as large. -/
private theorem aligned {n d : Nat} (few : Nat.size n ≤ 256) (some : 0 < Nat.size d)
    (le : Nat.size d ≤ Nat.size n) :
    d * 2 ^ (Nat.size n - Nat.size d) % 2 ^ 256 = d * 2 ^ (Nat.size n - Nat.size d) ∧
      n < d * 2 ^ (Nat.size n - Nat.size d + 1) := by
  constructor
  · apply Nat.mod_eq_of_lt
    calc d * 2 ^ (Nat.size n - Nat.size d)
        < 2 ^ Nat.size d * 2 ^ (Nat.size n - Nat.size d) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self d) (by positivity)
      _ = 2 ^ Nat.size n := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) few
  · calc n < 2 ^ Nat.size n := Nat.lt_size_self n
      _ = 2 ^ (Nat.size d - 1) * 2 ^ (Nat.size n - Nat.size d + 1) := by
          rw [← pow_add]; congr 1; omega
      _ ≤ d * 2 ^ (Nat.size n - Nat.size d + 1) :=
          Nat.mul_le_mul_right _ (Nat.lt_size.mp (by omega))

/-- A shorter number is smaller. -/
private theorem shorter {n d : Nat} (lt : Nat.size n < Nat.size d) : n < d :=
  Nat.lt_of_not_le fun le => Nat.not_lt.mpr (Nat.size_le_size le) lt

end

set_option maxRecDepth 65536 in
/-- The epilogue. -/
private theorem finish {n d : Nat} (host : Host p lib cell m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4400#64, 4400))
    (num : Owned p.readable p.writable 4 (r 10, 32)) (done : Exit p cell r m n d u heap) :
    Leads p lib ⟨coreRV64UintDivBase + 138#64, u, heap⟩
      (Returned ⟨coreRV64UintDivBase, r, m⟩ [(r 10, 32), (r 2 - 4400#64, 4400)] fun q heap =>
        q 10 = r 10 ∧ number heap (r 10) 32 = n / d) := by
  obtain ⟨code, u2, u8, u20, kept, frame, value⟩ := done
  obtain ⟨s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, sg, written⟩ := frame
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover⟩ := host
  have code' := code .uintDiv
  rv_run code'
  rv_run code'
  rv_return
  exact ⟨trivial, value⟩

set_option maxRecDepth 65536 in
/-- The number at A0 divided by the number at A1, which is not zero. -/
theorem leads_uintDiv (host : Host p lib cell m) (code : Linked p CoreUintRV64.image m)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 4400#64, 4400))
    (num : Owned p.readable p.writable 4 (r 10, 32)) (den : Shown p.readable 4 (r 11, 32))
    (gap : Apart (r 2 - 4400#64, 4400) (r 10, 32)) (gap' : Apart (r 2 - 4400#64, 4400) (r 11, 32))
    (some : number m (r 11) 32 ≠ 0) :
    Leads p lib ⟨coreRV64UintDivBase, r, m⟩
      (Returned ⟨coreRV64UintDivBase, r, m⟩ [(r 10, 32), (r 2 - 4400#64, 4400)] fun q heap =>
        q 10 = r 10 ∧ number heap (r 10) 32 = number m (r 10) 32 / number m (r 11) 32) := by
  have loop := fun s u heap post => @bits p lib cell m r u heap s post stack num gap
    (number m (r 11) 32) (number m (r 10) 32) host
  have finish := fun u heap => finish (p := p) (lib := lib) (u := u) (heap := heap)
    (n := number m (r 10) 32) (d := number m (r 11) 32) host link stack num
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover, _⟩ := host
  have code' := code .uintDiv
  rv_run code'
  rv_call leads_copy (n := 32) (al := 4) (be := 4) cover with q heap changes ⟨result, copy⟩
  have code' := code .uintDiv
  rv_run code'
  rv_call leads_copy (n := 32) (al := 4) (be := 4) cover with q' heap' changes' ⟨result', copy'⟩
  have code' := code .uintDiv
  rv_run code' 116
  suffices rest : ∀ u mid, Host p lib cell mid → Linked p CoreUintRV64.image mid →
      u 2 = r 2 - 208#64 → u 8 = r 10 → u 10 = r 2 - 168#64 → u 20 = cell → u 22 = r 2 - 200#64 →
      u 24 = r 2 - 168#64 → Keeps [3, 4, 27] u r → Frame cell r m mid →
      number mid (r 2 - 200#64) 32 = number m (r 11) 32 →
      number mid (r 2 - 168#64) 32 = number m (r 10) 32 → number mid (r 10) 32 = 0 →
      Leads p lib ⟨coreRV64UintDivBase + 116#64, u, mid⟩
        (Returned ⟨coreRV64UintDivBase, r, m⟩ [(r 10, 32), (r 2 - 4400#64, 4400)] fun q heap =>
          q 10 = r 10 ∧ number heap (r 10) 32 = number m (r 10) 32 / number m (r 11) 32) by
    refine rest _ _ host code ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by constructor <;> rv_fact) ?_ ?_ ?_
    all_goals try rv_fact
    · rw [number_changes (rs := [(r 10, 32)]) (m := heap') (by region) (by region),
        number_changes changes' (by region), copy.number,
        number_changes (rs := [(r 2 - 4400#64, 4400)]) (m := m) (by region) (by region)]
    · rw [number_changes (rs := [(r 10, 32)]) (m := heap') (by region) (by region), copy'.number,
        number_changes changes (by region),
        number_changes (rs := [(r 2 - 4400#64, 4400)]) (m := m) (by region) (by region)]
    · refine number_zero fun i lt => ?_
      rw [limb]
      interval_cases i <;> simp only [readMemory] <;> rfl
  clear host code code' copy copy' changes changes' result result' slotValue
  intro u mid host code u2 u8 u10 u20 u22 u24 kept frame divisor dividend zeros
  have code' := code .uintDiv
  rv_run code'
  rv_call leads_uintBits host code with q heap changes size
  rw [dividend] at size
  have code' := code .uintDiv
  rv_run code'
  rv_call leads_uintBits host code with q' heap' changes' size'
  obtain ⟨s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, sg, written⟩ := frame
  have frame : Frame cell r m heap' := by constructor <;> rv_fact
  rw [← sub_literal _ (b := 200) (c := 18446744073709551416) rfl,
    number_changes changes (by region), divisor] at size'
  have divisor : number heap' (r 2 - 200#64) 32 = number m (r 11) 32 :=
    (number_changes changes' (by region)).trans
      ((number_changes changes (by region)).trans divisor)
  have dividend : number heap' (r 2 - 168#64) 32 = number m (r 10) 32 :=
    (number_changes changes' (by region)).trans
      ((number_changes changes (by region)).trans dividend)
  have zeros : number heap' (r 10) 32 = 0 :=
    (number_changes changes' (by region)).trans ((number_changes changes (by region)).trans zeros)
  have large := number_lt m (r 10) 32
  have large' := number_lt m (r 11) 32
  generalize number m (r 11) 32 = d at *
  generalize number m (r 10) 32 = n at *
  rw [show 256 ^ 32 = 2 ^ 256 by norm_num] at large large'
  have few : Nat.size n ≤ 256 := Nat.size_le.mpr large
  have few' : Nat.size d ≤ 256 := Nat.size_le.mpr large'
  have one : 0 < Nat.size d := Nat.size_pos.mpr (Nat.pos_of_ne_zero some)
  have code' := code .uintDiv
  rv_run code'
  rw [narrow_ofNat, signed_small (by omega), ite_eq_right (fun h => by
    have := (ofNat_same (by omega) (by decide)).mp h; omega)]
  rv_run code'
  rw [narrow_ofNat, signed_small (by omega)]
  simp only [toInt_small (show Nat.size d < 2 ^ 63 by omega),
    toInt_small (show Nat.size n < 2 ^ 63 by omega), Nat.cast_le]
  refine leads_branch (fun h => ?_) fun h => ?_
  · have ⟨fits, rest⟩ := aligned few one h
    rv_run code'
    rw [bits_left h (by omega)]
    rv_call leads_uintShl host code with q'' heap'' changes'' ⟨result, shifted⟩
    rw [← sub_literal _ (b := 200) (c := 18446744073709551416) rfl, divisor, narrow_ofNat,
      toNat_small32 (by omega), fits] at shifted
    obtain ⟨s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, sg, written⟩ := frame
    have frame : Frame cell r m heap'' := by constructor <;> rv_fact
    have low : number heap'' (r 2 - 168#64) 32 = n :=
      (number_changes changes'' (by region)).trans dividend
    have quotient : number heap'' (r 10) 32 = 0 :=
      (number_changes changes'' (by region)).trans zeros
    have code' := code .uintDiv
    rv_run code' 208
    refine loop (Nat.size n - Nat.size d) _ _ _ code (by constructor <;> rv_fact) frame (by omega)
      ⟨shifted, ?_, ?_, ?_⟩ fun u heap done => finish _ _ done
    · rw [quotient, low, Nat.zero_mul, Nat.zero_add]
    · rwa [low]
    · rw [quotient, Nat.zero_mod]
  · refine finish _ _ ⟨code, by rv_fact, by rv_fact, by rv_fact, by rv_fact, frame, ?_⟩
    rw [zeros, Nat.div_eq_of_lt (shorter (Nat.lt_of_not_le h))]

end BtcLean.Impl.ISA.RV64.Chain
