import BtcLean.Impl.ISA.BlockImages.CoreUintAMD64
import BtcLean.Impl.ISA.Symbolic.Number
import BtcLean.Impl.ISA.X86.Chain.Host

/-!
  # Comparing 256-bit numbers in Core on x86-64

  CompareTo walks through both numbers from the highest word to the lowest and
  stops at the first difference. The result is a signed number of 32 bits.

  Checked claims:
  * `leads_uintCompare`: the function returns -1, 0 or 1 for a smaller, an
    equal or a larger first number.
  * `sign_more_iff`, `sign_le_iff`, `sign_less_iff`: the signed tests of the callers.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The result of a comparison. -/
def sign (x y : Nat) : BitVec 32 := if x < y then -1#32 else if x = y then 0#32 else 1#32

private theorem sign_less {x y : Nat} (h : x < y) : sign x y = 4294967295#32 := by
  rw [sign, ite_eq_left h]
  rfl

private theorem sign_more {x y : Nat} (h : y < x) : sign x y = 1#32 := by
  rw [sign, ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem sign_same {x y : Nat} (h : x = y) : sign x y = 0#32 := by
  rw [sign, ite_eq_right (by omega), ite_eq_left h]

/-- The result is positive for a larger first number. -/
theorem sign_more_iff (x y : Nat) : 0 < (sign x y).toInt ↔ y < x := by
  rcases lt_trichotomy x y with h | h | h
  · rw [sign_less h, iff_false_right (by omega)]
    decide
  · rw [sign_same h, iff_false_right (by omega)]
    decide
  · rw [sign_more h, iff_true_right h]
    decide

/-- The result is not positive for a first number that is not larger. -/
theorem sign_le_iff (x y : Nat) : (sign x y).toInt ≤ 0 ↔ x ≤ y := by
  rw [← not_lt (a := y), ← sign_more_iff]
  omega

variable {p : Permissions} {lib : Library} {fs : Word} {m : Memory} {r : Nat → Word} {f : Flags}

set_option maxRecDepth 65536 in
private theorem scan (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 24#64, 24)) (top : Shown (reads p) 8 (r 4, 8))
    (one : Shown (reads p) 1 (r 7, 32)) (two : Shown (reads p) 1 (r 6, 32))
    (first : Apart (r 4 - 24#64, 24) (r 7, 32)) (second : Apart (r 4 - 24#64, 24) (r 6, 32))
    (i : Nat) (lt : i < 8) (x y : Word) (g : Flags)
    (same : ∀ j, i < j → j < 8 → limb m (r 7) j = limb m (r 6) j) (heap : Memory)
    (made : heap = storeLE 8 m (r 4 + 18446744073709551600#64) (readLE m (fs + 40#64) 8))
    (code : Linked p CoreUintAMD64.image heap) :
    Leads p lib ⟨coreAMD64UintCompareBase + 32#64,
        gprs! r [0 ↦ BitVec.ofNat 64 (4 * i), 1 ↦ x, 2 ↦ y, 4 ↦ r 4 + 18446744073709551592#64],
        g, heap, fs⟩
      (Returned saved ⟨coreAMD64UintCompareBase, r, f, m, fs⟩ [(r 4 - 24#64, 24)] fun q _ =>
        (q 0).setWidth 32 = sign (number m (r 7) 32) (number m (r 6) 32)) := by
  obtain ⟨guard, guardFixed, keep, _⟩ := host
  have code := code .uintCompare
  subst made
  have small (c : Word) : ∀ j < 8, limb m c j < 2 ^ 32 := fun j _ => limb_lt m c j
  rw [number_words m (r 7) 8, number_words m (r 6) 8]
  induction i using Nat.strong_induction_on generalizing x y g with
  | _ i ih =>
    x_run code
    simp only [limb_low]
    refine leads_branch (fun less => ?_) fun notLess => ?_
    · x_run code
      x_run code
      x_return
      exact (sign_less (total_order (small _) lt less same)).symm
    x_run code
    simp only [limb_low]
    refine leads_branch (fun more => ?_) fun notMore => ?_
    · x_run code
      x_run code
      x_return
      exact (sign_more (total_order (small _) lt more fun j h h' => (same j h h').symm)).symm
    have eq : limb m (r 7) i = limb m (r 6) i := by omega
    rcases i with _ | i
    · x_run code
      x_run code
      x_run code
      x_return
      refine (sign_same (total_congr fun j h => ?_)).symm
      rcases j with _ | j
      · exact eq
      · exact same (j + 1) (Nat.succ_pos j) h
    · x_run code
      have next : BitVec.ofNat 64 (4 * i) ≠ 18446744073709551612#64 := by bv_omega
      rw [down_four, ite_eq_right next]
      refine ih i (Nat.lt_succ_self i) (by omega) _ _ _ fun j h h' => ?_
      rcases Nat.lt_or_eq_of_le h with h | rfl
      · exact same j h h'
      · exact eq

set_option maxRecDepth 65536 in
/-- The signed test for a negative result. -/
theorem sign_less_iff (x y : Nat) : (sign x y).toInt < 0 ↔ x < y := by
  rw [sign]
  split_ifs with h h' <;> simp [h]

/-- CompareTo returns the order of the two numbers that RDI and RSI point to. -/
theorem leads_uintCompare (host : Host p lib fs) (code : Linked p CoreUintAMD64.image m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 24#64, 24)) (top : Shown (reads p) 8 (r 4, 8))
    (one : Shown (reads p) 1 (r 7, 32)) (two : Shown (reads p) 1 (r 6, 32))
    (first : Apart (r 4 - 24#64, 24) (r 7, 32)) (second : Apart (r 4 - 24#64, 24) (r 6, 32)) :
    Leads p lib ⟨coreAMD64UintCompareBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64UintCompareBase, r, f, m, fs⟩ [(r 4 - 24#64, 24)] fun q _ =>
        (q 0).setWidth 32 = sign (number m (r 7) 32) (number m (r 6) 32)) := by
  have scan := fun x y g => scan (lib := lib) (f := f) host link df stack top one two first second
    7 (by decide) x y g (fun j h h' => by omega) _ rfl
  obtain ⟨guard, guardFixed, keep, _⟩ := host
  have code := code .uintCompare
  x_run code 32
  x_show 1 2
  exact scan _ _ _ ‹_›

end BtcLean.Impl.ISA.X86.Chain
