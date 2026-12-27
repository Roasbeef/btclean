import BtcLean.Impl.ISA.RV64.Chain.Host
import BtcLean.Impl.ISA.BlockImages.CoreUintRV64
import BtcLean.Impl.ISA.Symbolic.Number

/-!
  # Comparing a 256-bit number with a machine word in Core on RV64

  EqualTo checks that the six upper words of 32 bits are zero. Then it compares
  the two lower ones with the argument.

  Checked claims:
  * `leads_uintEqual`: the function returns 1 if the number is the argument and
    0 otherwise.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {cell : Word} {m : Memory} {r : Nat → Word}

set_option maxRecDepth 65536 in
private theorem loop (host : Host p lib cell m)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 32#64, 32))
    (one : Shown p.readable 4 (r 10, 32)) (gap : Apart (r 2 - 32#64, 32) (r 10, 32))
    {i : Nat} (most : i < 6) {u : Nat → Word}
    {heap : Memory} (code : Linked p CoreUintRV64.image heap)
    (u2 : u 2 = r 2 - 32#64) (u11 : u 11 = r 11) (u12 : u 12 = r 10 + 4#64) (u13 : u 13 = r 10)
    (u15 : u 15 = r 10 + BitVec.ofNat 64 (4 * (i + 2))) (u16 : u 16 = cell)
    (kept : Keeps CoreSha.saved u r)
    (s1 : readLE heap (r 2 - 8#64) 8 = r 1)
    (sg : readLE heap (r 2 - 24#64) 8 = readLE m cell 8)
    (changes : Changes [(r 2 - 32#64, 32)] m heap)
    (zeros : ∀ j, i + 2 < j → j < 8 → limb m (r 10) j = 0) :
    Leads p lib ⟨coreRV64UintEqualBase + 30#64, u, heap⟩
      (Returned ⟨coreRV64UintEqualBase, r, m⟩ [(r 2 - 32#64, 32)] fun q _ =>
        q 10 = if number m (r 10) 32 = (r 11).toNat then 1#64 else 0#64) := by
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover⟩ := host
  have code' := code .uintEqual
  have stop {j : Nat} (lt : 1 < j) (lt' : j < 8) (h : limb m (r 10) j ≠ 0) :
      0#64 = if number m (r 10) 32 = (r 11).toNat then 1#64 else 0#64 := by
    refine (ite_eq_right fun eq => ?_).symm
    have ge := total_ge (w := limb m (r 10)) lt'
    have pow : 2 ^ (32 * 2) ≤ 2 ^ (32 * j) := Nat.pow_le_pow_right (by decide) (by omega)
    have mul := Nat.mul_le_mul (Nat.one_le_iff_ne_zero.mpr h) pow
    have := (r 11).isLt
    rw [number_words _ _ 8] at eq
    omega
  have test (j : Nat) : ((readLE m (r 10 + BitVec.ofNat 64 (4 * j)) 4).setWidth 32).signExtend 64
      = 0#64 ↔ limb m (r 10) j = 0 := signed_four_zero _ _
  induction i generalizing u with
  | zero =>
    rv_run code'
    refine leads_branch (fun h => ?_) fun h => ?_
    · replace zeros : ∀ j, 1 < j → j < 8 → limb m (r 10) j = 0 := fun j one two => by
        rcases Nat.lt_or_eq_of_le one with one | rfl
        · exact zeros j one two
        · exact (test 2).mp h
      have value : number m (r 10) 32 = limb m (r 10) 0 + limb m (r 10) 1 * 2 ^ 32 := by
        rw [number_words _ _ 8, total_zeros (j := 2) (by decide) fun j one two => zeros j one two]
        simp [total]
      rv_run code'
      rw [value]
      rv_run code'
      have low := limb_lt m (r 10) 0
      have high : readLE m (r 10 + 4#64) 4 = r 11 >>> 32 ↔
          limb m (r 10) 1 = (r 11).toNat / 2 ^ 32 := by
        rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        rfl
      refine leads_branch (fun h => ?_) fun h => ?_
      · rv_run code'
        rv_run code'
        rv_return
        rw [high] at h
        have zero : (readLE m (r 10) 4).toNat = limb m (r 10) 0 := by simp [limb]
        have same : (readLE m (r 10) 4 - r 11 <<< 32 >>> 32).toNat < 1 ↔
            limb m (r 10) 0 + limb m (r 10) 1 * 2 ^ 32 = (r 11).toNat := by
          rw [BitVec.toNat_sub, zero, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
            Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, h]
          have := (r 11).isLt
          omega
        simp only [same]
      · rv_run code'
        rv_run code'
        rv_return
        rw [high] at h
        exact (ite_eq_right (by omega)).symm
    · rv_run code'
      rv_run code'
      rv_return
      exact stop (j := 2) (by decide) (by decide) (mt (test 2).mpr h)
  | succ i ih =>
    rv_run code'
    refine leads_branch (fun h => ?_) fun h => ?_
    · rv_run code' 30
      have more : r 10 + (BitVec.ofNat 64 (4 * (i + 1 + 2)) + 18446744073709551612#64) ≠
          r 10 + 4#64 := by bv_omega
      rw [ite_eq_right more, Nat.succ_add i 2, down_four]
      refine ih (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ fun j one two => ?_
      all_goals try rv_fact
      rcases Nat.lt_or_eq_of_le one with one | rfl
      · exact zeros j (by omega) two
      · exact (test _).mp h
    · rv_run code'
      rv_run code'
      rv_return
      exact stop (j := i + 1 + 2) (by omega) (by omega) (mt (test _).mpr h)

set_option maxRecDepth 65536 in
/-- EqualTo tells whether the number at A0 is the word A1. -/
theorem leads_uintEqual (host : Host p lib cell m) (code : Linked p CoreUintRV64.image m)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 32#64, 32))
    (one : Shown p.readable 4 (r 10, 32)) (gap : Apart (r 2 - 32#64, 32) (r 10, 32)) :
    Leads p lib ⟨coreRV64UintEqualBase, r, m⟩
      (Returned ⟨coreRV64UintEqualBase, r, m⟩ [(r 2 - 32#64, 32)] fun q _ =>
        q 10 = if number m (r 10) 32 = (r 11).toNat then 1#64 else 0#64) := by
  have loop := @loop p lib cell m r host link stack one gap
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover⟩ := host
  have code' := code .uintEqual
  rv_run code' 30
  refine loop (i := 5) (by decide) ‹_› ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ fun j one two => by omega
  all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain
