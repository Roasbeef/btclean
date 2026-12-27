import BtcLean.Impl.ISA.BlockImages.CoreUintRV64
import BtcLean.Impl.ISA.RV64.Chain.Host
import BtcLean.Impl.ISA.Symbolic.Number

/-!
  # Comparing 256-bit numbers in Core on RV64

  CompareTo walks through both numbers from the highest word to the lowest and
  stops at the first difference.

  Checked claims:
  * `leads_uintCompare`: the function returns -1, 0 or 1 for a smaller, an
    equal or a larger first number.
  * `order_more_iff`, `order_le_iff`: the signed tests of the callers.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The result of a comparison. -/
def order (x y : Nat) : Word := if x < y then -1#64 else if x = y then 0#64 else 1#64

private theorem order_less {x y : Nat} (h : x < y) : order x y = 18446744073709551615#64 := by
  rw [order, ite_eq_left h]
  rfl

private theorem order_more {x y : Nat} (h : y < x) : order x y = 1#64 := by
  rw [order, ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem order_same {x y : Nat} (h : x = y) : order x y = 0#64 := by
  rw [order, ite_eq_right (by omega), ite_eq_left h]

/-- The result is positive for a larger first number. -/
theorem order_more_iff (x y : Nat) : 0 < (order x y).toInt ↔ y < x := by
  rcases lt_trichotomy x y with h | h | h
  · rw [order_less h, iff_false_right (by omega)]
    decide
  · rw [order_same h, iff_false_right (by omega)]
    decide
  · rw [order_more h, iff_true_right h]
    decide

/-- The result is not positive for a first number that is not larger. -/
theorem order_le_iff (x y : Nat) : (order x y).toInt < 1 ↔ x ≤ y := by
  rw [← not_lt (a := y), ← order_more_iff]
  omega

variable {p : Permissions} {lib : Library} {cell a b : Word} {m : Memory} {r : Nat → Word}

set_option maxRecDepth 65536 in
private theorem scan (host : Host p lib cell m)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 32#64, 32))
    (one : Shown p.readable 4 (a, 32)) (two : Shown p.readable 4 (b, 32))
    (first : Apart (r 2 - 32#64, 32) (a, 32)) (second : Apart (r 2 - 32#64, 32) (b, 32))
    (i : Nat) (lt : i < 8) (x y : Word)
    (same : ∀ j, i < j → j < 8 → limb m a j = limb m b j) (heap : Memory)
    (made : heap = storeLE 8 (storeLE 8 m (r 2 + 18446744073709551592#64) (readLE m cell 8))
      (r 2 + 18446744073709551608#64) (r 1)) (code : Linked p CoreUintRV64.image heap) :
    Leads p lib ⟨coreRV64UintCompareBase + 28#64,
        regs! r [2 ↦ r 2 + 18446744073709551584#64, 10 ↦ a, 11 ↦ b + BitVec.ofNat 64 (4 * i),
          12 ↦ cell, 13 ↦ x, 14 ↦ y, 15 ↦ a + BitVec.ofNat 64 (4 * i)], heap⟩
      (Returned ⟨coreRV64UintCompareBase, r, m⟩ [(r 2 - 32#64, 32)] fun q _ =>
        q 10 = order (number m a 32) (number m b 32)) := by
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := host
  have code := code .uintCompare
  subst made
  have small (c : Word) : ∀ j < 8, limb m c j < 2 ^ 32 := fun j _ => limb_lt m c j
  rw [number_words m a 8, number_words m b 8]
  induction i using Nat.strong_induction_on generalizing x y with
  | _ i ih =>
    rv_run code
    simp only [signed_lt, limb_low]
    refine leads_branch (fun less => ?_) fun notLess => ?_
    · rv_run code
      rv_run code
      rv_return
      exact (order_less (total_order (small a) lt less same)).symm
    rv_run code
    simp only [signed_lt, limb_low]
    refine leads_branch (fun more => ?_) fun notMore => ?_
    · rv_run code
      rv_run code
      rv_return
      exact (order_more (total_order (small b) lt more fun j h h' => (same j h h').symm)).symm
    have eq : limb m a i = limb m b i := by omega
    rv_run code
    rcases i with _ | i
    · rw [ite_eq_left (by simp)]
      rv_run code
      rv_run code
      rv_return
      refine (order_same (total_congr fun j h => ?_)).symm
      rcases j with _ | j
      · exact eq
      · exact same (j + 1) (Nat.succ_pos j) h
    · have next : (a : Word) ≠ a + BitVec.ofNat 64 (4 * (i + 1)) := by bv_omega
      rw [ite_eq_right next, down_four]
      rv_run code 28
      refine ih i (Nat.lt_succ_self i) (by omega) _ _ fun j h h' => ?_
      rcases Nat.lt_or_eq_of_le h with h | rfl
      · exact same j h h'
      · exact eq

set_option maxRecDepth 65536 in
/-- CompareTo returns the order of the two numbers that A0 and A1 point to. -/
theorem leads_uintCompare (host : Host p lib cell m) (code : Linked p CoreUintRV64.image m)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 32#64, 32))
    (one : Shown p.readable 4 (r 10, 32)) (two : Shown p.readable 4 (r 11, 32))
    (first : Apart (r 2 - 32#64, 32) (r 10, 32)) (second : Apart (r 2 - 32#64, 32) (r 11, 32)) :
    Leads p lib ⟨coreRV64UintCompareBase, r, m⟩
      (Returned ⟨coreRV64UintCompareBase, r, m⟩ [(r 2 - 32#64, 32)] fun q _ =>
        q 10 = order (number m (r 10) 32) (number m (r 11) 32)) := by
  have scan := fun x y => scan (lib := lib) host link stack one two first second 7 (by decide) x y
    (fun j h h' => by omega) _ rfl
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := host
  have code := code .uintCompare
  rv_run code 28
  rv_show 10 13 14
  exact scan _ _ ‹_›

end BtcLean.Impl.ISA.RV64.Chain
