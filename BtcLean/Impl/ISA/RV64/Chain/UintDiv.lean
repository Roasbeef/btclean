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
variable (host : Host p lib cell m) (link : (r 1).toNat % 2 = 0)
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
    rw [one, two, ← BitVec.ofNat_add (limb start (r 2 - 168#64) i), ← BitVec.ofNat_add c] at code ⊢
    have small := limb_lt start (r 2 - 168#64) i
    have small' := limb_lt start (r 2 - 136#64) i
    have place := near_base (r 2) (BitVec.ofNat 64 (4 * i)) (a := 18446744073709551448) (b := 168) rfl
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
end

end BtcLean.Impl.ISA.RV64.Chain
