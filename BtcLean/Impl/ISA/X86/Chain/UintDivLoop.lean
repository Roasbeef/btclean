import BtcLean.Impl.ISA.BlockImages.CoreDataAMD64
import BtcLean.Impl.ISA.BlockImages.CoreUintAMD64
import BtcLean.Impl.ISA.Symbolic.Limbs
import BtcLean.Impl.ISA.X86.Chain.Constant

/-!
  # The steps of the 256-bit division in Core on x86-64

  Each turn of the main loop compares the rest of the dividend with the
  shifted divisor. If the divisor fits, the turn subtracts it and sets a bit
  of the quotient. The subtraction adds the negated divisor.

  Checked claims:
  * `uintDiv_compare`: the comparison decides whether the divisor fits.
  * `uintDiv_subtract`: the function subtracts a divisor that fits.
  * `uintDiv_mark`: the function sets the bit of the quotient.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {fs : Word} {m heap : Memory} {r u : Nat → Word}
  {g : Flags} {i j s c : Nat} {post : State → Prop}

/-- The registers of the main loop for the bit `s`. The frame has the shifted
divisor at `r 4 - 168`, the rest of the dividend at `r 4 - 136` and the
negated divisor at `r 4 - 104`. -/
structure UintDivRegs (r : Nat → Word) (s : Word) (u : Nat → Word) : Prop where
  u3 : u 3 = r 7
  u4 : u 4 = r 4 - 168#64
  u5 : u 5 = r 4 - 72#64
  u12 : u 12 = s
  u13 : u 13 = r 4 - 168#64
  u14 : u 14 = r 4 - 136#64
  u15 : u 15 = r 4 - 104#64
  forward : Forward u

section
variable (host : Host p lib fs)
  (stack : Owned (reads p) (writes p) 16 (r 4 - 248#64, 248))
  (num : Owned (reads p) (writes p) 4 (r 7, 32))
  (code : Linked p CoreUintAMD64.image heap)

section Compare
include host stack code

set_option maxRecDepth 65536 in
/-- The comparison of the dividend at `r 4 - 136` with the divisor at `r 4 - 168`. -/
theorem uintDiv_compare {s : Word} (regs : UintDivRegs r s u)
    (u2 : u 2 = BitVec.ofNat 64 (4 * j)) (lt : j < 8)
    (same : ∀ i, j < i → i < 8 →
      limb heap (r 4 - 136#64) i = limb heap (r 4 - 168#64) i)
    (less : ∀ u g, UintDivRegs r s u →
      number heap (r 4 - 136#64) 32 < number heap (r 4 - 168#64) 32 →
      Leads p lib ⟨coreAMD64UintDivBase + 356#64, u, g, heap, fs⟩ post)
    (more : ∀ u g, UintDivRegs r s u →
      number heap (r 4 - 168#64) 32 ≤ number heap (r 4 - 136#64) 32 →
      Leads p lib ⟨coreAMD64UintDivBase + 231#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64UintDivBase + 200#64, u, g, heap, fs⟩ post := by
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  induction j using Nat.strong_induction_on generalizing u g with
  | _ j ih =>
    obtain ⟨u3, u4, u5, u12, u13, u14, u15, forward⟩ := regs
    have code' := code .uintDiv
    have small := limb_lt heap (r 4 - 136#64)
    have small' := limb_lt heap (r 4 - 168#64)
    x_run code'
    rw [near_base _ _ (a := 18446744073709551480) (b := 136) rfl,
      near_base _ _ (a := 18446744073709551448) (b := 168) rfl, readLE_limb, readLE_limb]
    simp only [narrow_ofNat, toNat_small32 (small j), toNat_small32 (small' j)]
    refine leads_branch (fun h => ?_) fun h => ?_
    · refine less _ _ (by constructor <;> x_fact) ?_
      rw [number_words _ _ 8, number_words _ _ 8]
      exact total_order (fun i _ => small i) lt h same
    · x_run code'
      rw [← sub_literal _ (b := 136) (c := 18446744073709551480) rfl,
        ← sub_literal _ (b := 168) (c := 18446744073709551448) rfl]
      simp only [narrow_ofNat, toNat_small32 (small j), toNat_small32 (small' j)]
      refine leads_branch (fun h => ?_) fun h => ?_
      · refine more _ _ (by constructor <;> x_fact) (Nat.le_of_lt ?_)
        rw [number_words _ _ 8, number_words _ _ 8]
        exact total_order (fun i _ => small' i) lt h fun i one two => (same i one two).symm
      · have same' : ∀ i, j ≤ i → i < 8 →
            limb heap (r 4 - 136#64) i = limb heap (r 4 - 168#64) i := fun i one two => by
          rcases Nat.lt_or_eq_of_le one with one | rfl
          · exact same i one two
          · omega
        cases j with
        | zero =>
          x_run code' 231
          refine more _ _ (by constructor <;> x_fact) (Nat.le_of_eq ?_)
          rw [number_words _ _ 8, number_words _ _ 8]
          exact total_congr fun i lt => (same' i (Nat.zero_le i) lt).symm
        | succ n =>
          x_run code'
          rw [down_four, ite_eq_right (by bv_omega)]
          exact ih n (Nat.lt_succ_self n) (by constructor <;> x_fact) (by x_fact) (by omega)
            fun i one two => same' i one two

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
/-- The increment of the number at `r 4 - 104`. -/
private theorem increment {s : Word} {start : Memory} {t : Nat} (regs : UintDivRegs r s u)
    (u7 : u 7 = r 4 - 104#64)
    (u0 : u 0 = r 4 - 104#64 + BitVec.ofNat 64 (4 * i)) (lt : i < 8)
    (changes : Changes [(r 4 - 104#64, 32)] start heap)
    (value : number heap (r 4 - 104#64) 32 + 2 ^ (32 * i) = t + 1)
    (more : ∀ u g heap, Linked p CoreUintAMD64.image heap → UintDivRegs r s u →
      u 7 = r 4 - 104#64 → Changes [(r 4 - 104#64, 32)] start heap →
      number heap (r 4 - 104#64) 32 = (t + 1) % 2 ^ 256 →
      Leads p lib ⟨coreAMD64UintDivBase + 294#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64UintDivBase + 280#64, u, g, heap, fs⟩ post := by
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  induction h : 8 - i generalizing i u g heap with
  | zero => omega
  | succ n ih =>
    obtain ⟨u3, u4, u5, u12, u13, u14, u15, forward⟩ := regs
    have code' := code .uintDiv
    have small := limb_lt heap (r 4 - 104#64) i
    x_run code'
    have load : readLE heap (r 4 + (18446744073709551512#64 + BitVec.ofNat 64 (4 * i))) 4 =
        BitVec.ofNat 64 (limb heap (r 4 - 104#64) i) := by
      rw [near_base _ _ (b := 104) rfl, readLE_limb]
    rw [load, narrow_ofNat, ← BitVec.ofNat_add (n := 32)] at code ⊢
    have update := total_update heap (r 4 - 104#64)
      ((BitVec.ofNat 32 (limb heap (r 4 - 104#64) i + 1)).setWidth 64) lt (by decide : 8 < 2 ^ 30)
    rw [wide_toNat, BitVec.toNat_ofNat, Nat.mod_mod, ← number_words _ _ 8, ← number_words _ _ 8,
      show 4 * 8 = 32 from rfl, ← near_base _ _ (a := 18446744073709551512) (b := 104) rfl]
      at update
    clear load
    generalize limb heap (r 4 - 104#64) i = w at small code update ⊢
    have fits := number_lt (storeLE 4 heap (r 4 + (18446744073709551512#64 +
      BitVec.ofNat 64 (4 * i))) ((BitVec.ofNat 32 (w + 1)).setWidth 64)) (r 4 - 104#64) 32
    rw [show 256 ^ 32 = 2 ^ 256 by norm_num] at fits
    have zero : BitVec.ofNat 32 (w + 1) = 0#32 ↔ (w + 1) % 2 ^ 32 = 0 := by
      rw [← BitVec.toNat_inj, BitVec.toNat_ofNat]
      rfl
    simp only [zero]
    refine leads_branch (fun h => ?_) fun h => ?_
    · rw [h] at update
      have carried := carry_out update value (by omega : w + 1 = 2 ^ 32)
        (by rw [← pow_add]; congr 1; omega : 2 ^ (32 * (i + 1)) = 2 ^ 32 * 2 ^ (32 * i))
      have code' := code .uintDiv
      x_run code'
      by_cases last : i = 7
      · subst last
        rw [ite_eq_left (by simp)]
        refine more _ _ _ code (by constructor <;> x_fact) (by x_fact) (by region) ?_
        exact wrapped carried fits
      · rw [step_up, ite_eq_right (far_ne _ (by omega))]
        exact ih (i := i + 1) code (by constructor <;> x_fact) (by x_fact)
          (by x_fact) (by omega) (by region) carried (by omega)
    · refine more _ _ _ code (by constructor <;> x_fact) (by x_fact) (by region) ?_
      rw [Nat.mod_eq_of_lt (by omega : w + 1 < 2 ^ 32), Nat.add_mul] at update
      rw [Nat.mod_eq_of_lt (by omega)]
      omega

end Increment

/-- The words below `i` hold the sum and `c` is the carry. -/
private def Added (r : Nat → Word) (start heap : Memory) (i c : Nat) : Prop :=
  total (limb heap (r 4 - 136#64)) i + c * 2 ^ (32 * i) =
    total (limb start (r 4 - 136#64)) i + total (limb start (r 4 - 104#64)) i

section Add
include host stack code

set_option maxRecDepth 65536 in
/-- The addition of the number at `r 4 - 104` to the one at `r 4 - 136`. -/
private theorem add {s : Word} {start : Memory} (regs : UintDivRegs r s u)
    (u0 : u 0 = r 4 - 136#64 + BitVec.ofNat 64 (4 * i))
    (u7 : u 7 = r 4 - 104#64 + BitVec.ofNat 64 (4 * i))
    (u2 : u 2 = BitVec.ofNat 64 c) (few : c < 2 ^ 32) (lt : i < 8)
    (changes : Changes [(r 4 - 136#64, 32)] start heap)
    (rest : ∀ j, i ≤ j → j < 8 → limb heap (r 4 - 136#64) j = limb start (r 4 - 136#64) j)
    (done : Added r start heap i c)
    (more : ∀ u g heap, Linked p CoreUintAMD64.image heap → UintDivRegs r s u →
      Changes [(r 4 - 136#64, 32)] start heap →
      number heap (r 4 - 136#64) 32 =
        (number start (r 4 - 136#64) 32 + number start (r 4 - 104#64) 32) % 2 ^ 256 →
      Leads p lib ⟨coreAMD64UintDivBase + 335#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64UintDivBase + 304#64, u, g, heap, fs⟩ post := by
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  induction h : 8 - i generalizing i c u g heap with
  | zero => omega
  | succ n ih =>
    obtain ⟨u3, u4, u5, u12, u13, u14, u15, forward⟩ := regs
    have code' := code .uintDiv
    x_run code'
    have one : readLE heap (r 4 + (18446744073709551480#64 + BitVec.ofNat 64 (4 * i))) 4 =
        BitVec.ofNat 64 (limb start (r 4 - 136#64) i) := by
      rw [near_base _ _ (b := 136) rfl, readLE_limb, rest i le_rfl lt]
    have two : readLE start (r 4 + (18446744073709551512#64 + BitVec.ofNat 64 (4 * i))) 4 =
        BitVec.ofNat 64 (limb start (r 4 - 104#64) i) := by
      rw [near_base _ _ (b := 104) rfl, readLE_limb]
    rw [one, two, ← BitVec.ofNat_add (limb start (r 4 - 136#64) i), ← BitVec.ofNat_add c,
      narrow_ofNat] at code ⊢
    have small := limb_lt start (r 4 - 136#64) i
    have small' := limb_lt start (r 4 - 104#64) i
    have place := near_base (r 4) (BitVec.ofNat 64 (4 * i)) (a := 18446744073709551480)
      (b := 136) rfl
    have sum := carry_step (x := limb start (r 4 - 136#64) i + limb start (r 4 - 104#64) i) done
    have added : Added r start (storeLE 4 heap (r 4 + (18446744073709551480#64 +
        BitVec.ofNat 64 (4 * i))) ((BitVec.ofNat 32 (c + (limb start (r 4 - 136#64) i +
          limb start (r 4 - 104#64) i))).setWidth 64)) (i + 1)
        ((c + (limb start (r 4 - 136#64) i + limb start (r 4 - 104#64) i)) / 2 ^ 32) := by
      rw [Added, total, total, total, place, total_store _ _ _ (by omega) le_rfl,
        limb_store _ _ _ (by omega) (by omega), ite_eq_left rfl, wide_toNat, BitVec.toNat_ofNat,
        Nat.mod_mod, sum]
      ring
    have rest' : ∀ j, i + 1 ≤ j → j < 8 → limb (storeLE 4 heap (r 4 + (18446744073709551480#64 +
        BitVec.ofNat 64 (4 * i))) ((BitVec.ofNat 32 (c + (limb start (r 4 - 136#64) i +
          limb start (r 4 - 104#64) i))).setWidth 64)) (r 4 - 136#64) j =
            limb start (r 4 - 136#64) j := by
      intro j le lt
      rw [place, limb_store _ _ _ (by omega) (by omega), ite_eq_right (by omega)]
      exact rest j (by omega) lt
    rw [step_up, upper_half (by omega)]
    clear one two sum place
    have low : (c + (limb start (r 4 - 136#64) i + limb start (r 4 - 104#64) i)) / 2 ^ 32 <
        2 ^ 32 := by omega
    by_cases last : i = 7
    · subst last
      rw [ite_eq_left (by simp)]
      refine more _ _ _ code (by constructor <;> x_fact) (by region) ?_
      rw [number_words _ _ 8, number_words _ _ 8, number_words _ _ 8, ← added,
        show 32 * (7 + 1) = 256 from rfl, Nat.add_mul_mod_self_right]
      exact (Nat.mod_eq_of_lt (total_lt fun i _ => limb_lt _ _ _)).symm
    · rw [ite_eq_right (far_ne _ (by omega))]
      exact ih (i := i + 1) code (by constructor <;> x_fact) (by x_fact) (by x_fact)
        (by x_fact) low (by omega) (by region) rest' added (by omega)

end Add

/-- Adding the negated number subtracts. -/
private theorem difference {a b : Nat} (le : b ≤ a) (fits : a < 256 ^ 32) :
    (a + (2 ^ 256 - 1 - b + 1) % 2 ^ 256) % 2 ^ 256 = a - b := by
  rw [show 256 ^ 32 = 2 ^ 256 by norm_num] at fits
  omega

section Subtract
include host stack code

set_option maxRecDepth 65536 in
/-- The subtraction of the divisor at `r 4 - 168` from the dividend at `r 4 - 136`. -/
theorem uintDiv_subtract {s : Word} (shown : Shown (reads p) 16 (12692032#64, 16))
    (fixed : Fixed (writes p) (12692032#64, 16))
    (one : readLE heap 12692032#64 8 = 18446744073709551615#64)
    (two : readLE heap 12692040#64 8 = 18446744073709551615#64) (regs : UintDivRegs r s u)
    (le : number heap (r 4 - 168#64) 32 ≤ number heap (r 4 - 136#64) 32)
    (more : ∀ u g next, Linked p CoreUintAMD64.image next → UintDivRegs r s u →
      Changes [(r 4 - 136#64, 64)] heap next →
      number next (r 4 - 136#64) 32 =
        number heap (r 4 - 136#64) 32 - number heap (r 4 - 168#64) 32 →
      Leads p lib ⟨coreAMD64UintDivBase + 335#64, u, g, next, fs⟩ post) :
    Leads p lib ⟨coreAMD64UintDivBase + 231#64, u, g, heap, fs⟩ post := by
  have negate := fun u g heap => @increment p lib fs heap r u g 0 post host stack
  have sum := fun u g heap => @add p lib fs heap r u g 0 0 post host stack
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨u3, u4, u5, u12, u13, u14, u15, forward⟩ := regs
  have code' := code .uintDiv
  x_run code' 280
  suffices rest : ∀ u g mid, Linked p CoreUintAMD64.image mid → UintDivRegs r s u →
      u 0 = r 4 - 104#64 → u 7 = r 4 - 104#64 → Changes [(r 4 - 104#64, 32)] heap mid →
      number mid (r 4 - 104#64) 32 + number heap (r 4 - 168#64) 32 + 1 = 2 ^ 256 →
      Leads p lib ⟨coreAMD64UintDivBase + 280#64, u, g, mid, fs⟩ post from
    rest _ _ _ code (by constructor <;> x_fact) (by x_fact) (by x_fact) (by region)
      (by apply number_not <;> x_fact <;> exact BitVec.xor_comm _ _)
  clear code code'
  intro u g mid code regs u0 u7 changes flipped
  refine negate u g mid (start := mid) (t := 2 ^ 256 - 1 - number heap (r 4 - 168#64) 32) code
    regs u7 (by x_fact) (by decide) Changes.refl (by omega) ?_
  clear code regs u0 u7
  intro u g neg code regs u7 flips value
  have dividend : number neg (r 4 - 136#64) 32 = number heap (r 4 - 136#64) 32 :=
    (number_changes flips (by region)).trans (number_changes changes (by region))
  obtain ⟨u3, u4, u5, u12, u13, u14, u15, forward⟩ := regs
  have code' := code .uintDiv
  x_run code' 304
  refine sum _ _ neg code (start := neg) (by constructor <;> x_fact) (by x_fact) (by x_fact)
    (by x_fact) (by decide) (by decide) Changes.refl (fun _ _ _ => rfl) (by simp [Added, total])
    fun u g last code regs adds result => more u g last code regs (by region) ?_
  rw [result, dividend, value]
  have fits := number_lt heap (r 4 - 136#64) 32
  exact difference le fits

end Subtract

/-- The word that contains the bit `s`. -/
private theorem word_of_bit (few : s < 256) :
    (((BitVec.ofNat 64 s).setWidth 32).sshiftRight 5).signExtend 64 = BitVec.ofNat 64 (s / 32) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_sshiftRight, narrow_ofNat,
    toInt_small32 (by omega), toInt_small (by omega), Int.shiftRight_eq_div_pow]
  rfl

section Mark
include host num code

set_option maxRecDepth 65536 in
/-- The function sets the bit `s` of the quotient. -/
theorem uintDiv_mark (regs : UintDivRegs r (BitVec.ofNat 64 s) u) (few : s < 256)
    (clean : number heap (r 7) 32 % 2 ^ (s + 1) = 0)
    (more : ∀ u g next, Linked p CoreUintAMD64.image next → UintDivRegs r (BitVec.ofNat 64 s) u →
      Changes [(r 7, 32)] heap next →
      number next (r 7) 32 = number heap (r 7) 32 + 2 ^ s →
      Leads p lib ⟨coreAMD64UintDivBase + 356#64, u, g, next, fs⟩ post) :
    Leads p lib ⟨coreAMD64UintDivBase + 335#64, u, g, heap, fs⟩ post := by
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨u3, u4, u5, u12, u13, u14, u15, forward⟩ := regs
  have code' := code .uintDiv
  x_run code' 353
  rw [word_of_bit few]
  x_run code' 356
  rw [shift_two, readLE_limb, narrow_ofNat, narrow_ofNat, toNat_small32 (by omega : s < 2 ^ 32)]
    at code ⊢
  refine more _ _ _ code (by constructor <;> x_fact) (by region) (number_bit few clean ?_)
  rw [wide_toNat, Nat.mod_eq_of_lt (BitVec.isLt _), BitVec.toNat_or,
    toNat_small32 (limb_lt _ _ _), BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  congr 1
  rw [show (1#32).toNat = 1 from rfl, Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))

end Mark

end

end BtcLean.Impl.ISA.X86.Chain
