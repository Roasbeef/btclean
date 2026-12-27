import BtcLean.Impl.ISA.BlockImages.CoreUintAMD64
import BtcLean.Impl.ISA.Symbolic.Number
import BtcLean.Impl.ISA.X86.Chain.Host

/-!
  # Comparing a 256-bit number with a machine word in Core on x86-64

  EqualTo checks that the six upper words of 32 bits are zero. Then it compares
  the two lower ones with the argument.

  Checked claims:
  * `leads_uintEqual`: the function returns 1 if the number is the argument and
    0 otherwise.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {fs : Word} {m : Memory} {r : Nat → Word} {f : Flags}

private theorem test_zero (a : Word) : (readLE m a 4).setWidth 32 = 0#32 ↔
    (readLE m a 4).toNat = 0 := by
  have small := four_lt m a
  rw [← BitVec.toNat_inj, BitVec.toNat_setWidth, Nat.mod_eq_of_lt small]
  rfl

set_option maxRecDepth 65536 in
private theorem loop (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 24#64, 24)) (top : Shown (reads p) 8 (r 4, 8))
    (one : Shown (reads p) 4 (r 7, 32)) (gap : Apart (r 4 - 24#64, 24) (r 7, 32))
    {i : Nat} (most : i < 6) {u : Nat → Word} {g : Flags} {heap : Memory}
    (code : Linked p CoreUintAMD64.image heap)
    (u0 : u 0 = r 7 + BitVec.ofNat 64 (4 * (i + 2))) (u2 : u 2 = r 7 + 4#64)
    (u4 : u 4 = r 4 - 24#64) (u6 : u 6 = r 6) (u7 : u 7 = r 7)
    (kept : Keeps [3, 5, 12, 13, 14, 15, 48] u r)
    (sg : readLE heap (r 4 - 16#64) 8 = readLE m (fs + 40#64) 8)
    (changes : Changes [(r 4 - 24#64, 24)] m heap)
    (zeros : ∀ j, i + 2 < j → j < 8 → limb m (r 7) j = 0) :
    Leads p lib ⟨coreAMD64UintEqualBase + 32#64, u, g, heap, fs⟩
      (Returned saved ⟨coreAMD64UintEqualBase, r, f, m, fs⟩ [(r 4 - 24#64, 24)] fun q _ =>
        q 0 = if number m (r 7) 32 = (r 6).toNat then 1#64 else 0#64) := by
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .uintEqual
  have stop {j : Nat} (lt : 1 < j) (lt' : j < 8) (h : limb m (r 7) j ≠ 0) :
      0#64 = if number m (r 7) 32 = (r 6).toNat then 1#64 else 0#64 := by
    refine (ite_eq_right fun eq => ?_).symm
    have ge := total_ge (w := limb m (r 7)) lt'
    have pow : 2 ^ (32 * 2) ≤ 2 ^ (32 * j) := Nat.pow_le_pow_right (by decide) (by omega)
    have mul := Nat.mul_le_mul (Nat.one_le_iff_ne_zero.mpr h) pow
    have := (r 6).isLt
    rw [number_words _ _ 8] at eq
    omega
  have test (j : Nat) : (readLE m (r 7 + BitVec.ofNat 64 (4 * j)) 4).setWidth 32 = 0#32 ↔
      limb m (r 7) j = 0 := test_zero _
  induction i generalizing u g with
  | zero =>
    x_run code'
    refine leads_branch (fun h => ?_) fun h => ?_
    · replace zeros : ∀ j, 1 < j → j < 8 → limb m (r 7) j = 0 := fun j one two => by
        rcases Nat.lt_or_eq_of_le one with one | rfl
        · exact zeros j one two
        · exact (test 2).mp h
      have value : number m (r 7) 32 = limb m (r 7) 0 + limb m (r 7) 1 * 2 ^ 32 := by
        rw [number_words _ _ 8, total_zeros (j := 2) (by decide) fun j one two => zeros j one two]
        simp [total]
      have low := limb_lt m (r 7) 0
      have high : readLE m (r 7 + 4#64) 4 = r 6 >>> 32 ↔
          limb m (r 7) 1 = (r 6).toNat / 2 ^ 32 := by
        rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        rfl
      x_run code'
      x_run code'
      rw [value]
      refine leads_branch (fun h => ?_) fun h => ?_
      · x_run code'
        x_run code'
        x_return
        rw [high] at h
        have same : (readLE m (r 7) 4).setWidth 32 = (r 6).setWidth 32 ↔
            limb m (r 7) 0 + limb m (r 7) 1 * 2 ^ 32 = (r 6).toNat := by
          have first := limb_low m (r 7) 0
          rw [Nat.mul_zero, BitVec.add_zero] at first
          rw [← BitVec.toNat_inj, first, BitVec.toNat_setWidth, h]
          omega
        simp only [same]
        split <;> rfl
      · x_run code'
        x_run code'
        x_return
        rw [high] at h
        exact (ite_eq_right (by omega)).symm
    · x_run code'
      x_run code'
      x_return
      exact stop (j := 2) (by decide) (by decide) (mt (test 2).mpr h)
  | succ i ih =>
    x_run code'
    refine leads_branch (fun h => ?_) fun h => ?_
    · x_run code' 32
      have more : r 7 + (BitVec.ofNat 64 (4 * (i + 1 + 2)) + 18446744073709551612#64) ≠
          r 7 + 4#64 := by bv_omega
      rw [ite_eq_right more, Nat.succ_add i 2, down_four]
      refine ih (by omega) ?_ ?_ ?_ ?_ ?_ ?_ fun j one two => ?_
      all_goals try x_fact
      rcases Nat.lt_or_eq_of_le one with one | rfl
      · exact zeros j (by omega) two
      · exact (test _).mp h
    · x_run code'
      x_run code'
      x_return
      exact stop (j := i + 1 + 2) (by omega) (by omega) (mt (test _).mpr h)

set_option maxRecDepth 65536 in
/-- EqualTo tells whether the number at RDI is the word RSI. -/
theorem leads_uintEqual (host : Host p lib fs) (code : Linked p CoreUintAMD64.image m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 24#64, 24)) (top : Shown (reads p) 8 (r 4, 8))
    (one : Shown (reads p) 4 (r 7, 32)) (gap : Apart (r 4 - 24#64, 24) (r 7, 32)) :
    Leads p lib ⟨coreAMD64UintEqualBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64UintEqualBase, r, f, m, fs⟩ [(r 4 - 24#64, 24)] fun q _ =>
        q 0 = if number m (r 7) 32 = (r 6).toNat then 1#64 else 0#64) := by
  have loop := @loop p lib fs m r f host link df stack top one gap
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .uintEqual
  x_run code' 32
  refine loop (i := 5) (by decide) ‹_› ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ fun j one two => by omega
  all_goals x_fact

end BtcLean.Impl.ISA.X86.Chain
