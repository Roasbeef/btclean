import BtcLean.Impl.ISA.RV64.Chain.Host
import BtcLean.Impl.ISA.BlockImages.CoreUintRV64
import BtcLean.Impl.ISA.Symbolic.Number

/-!
  # From a hash to a number in Core on RV64

  UintToArith256 clears the result and copies eight words of four bytes.

  Checked claims:
  * `leads_uintToArith`: the result is the number whose little-endian bytes
    are the hash.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {cell a b : Word} {m : Memory} {r : Nat → Word}

set_option maxRecDepth 65536 in
private theorem loop (host : Host p lib cell m)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 4144#64, 4144))
    (dst : Owned p.readable p.writable 4 (r 10, 32)) (src : Shown p.readable 1 (r 11, 32))
    (one : Apart (r 2 - 4144#64, 4144) (r 10, 32)) (two : Apart (r 2 - 4144#64, 4144) (r 11, 32))
    (gap : Apart (r 10, 32) (r 11, 32)) {i k : Nat} (count : i + k = 7) {u : Nat → Word}
    {heap : Memory} (code : Linked p CoreUintRV64.image heap)
    (u2 : u 2 = r 2 - 48#64) (u6 : u 6 = r 11 + 32#64) (u9 : u 9 = r 10)
    (u11 : u 11 = r 11 + BitVec.ofNat 64 (4 * i)) (u14 : u 14 = r 10 + BitVec.ofNat 64 (4 * i))
    (u15 : u 15 = r 2 - 44#64) (u18 : u 18 = cell)
    (kept : Keeps [3, 4, 19, 20, 21, 22, 23, 24, 25, 26, 27] u r)
    (s1 : readLE heap (r 2 - 8#64) 8 = r 1) (s8 : readLE heap (r 2 - 16#64) 8 = r 8)
    (s9 : readLE heap (r 2 - 24#64) 8 = r 9) (s18 : readLE heap (r 2 - 32#64) 8 = r 18)
    (sg : readLE heap (r 2 - 40#64) 8 = readLE m cell 8)
    (changes : Changes [(r 10, 32), (r 2 - 4144#64, 4144)] m heap)
    (done : ∀ j < i, limb heap (r 10) j = limb m (r 11) j) :
    Leads p lib ⟨coreRV64UintToArithBase + 54#64, u, heap⟩
      (Returned ⟨coreRV64UintToArithBase, r, m⟩ [(r 10, 32), (r 2 - 4144#64, 4144)] fun q heap =>
        q 10 = r 10 ∧ number heap (r 10) 32 = number m (r 11) 32) := by
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover⟩ := host
  have copied {i : Nat} {heap : Memory} {v0 v1 v2 v3 : Word} (small : i < 8)
      (done : ∀ j < i, limb heap (r 10) j = limb m (r 11) j) : ∀ j < i + 1,
      limb (storeLE 4 (storeLE 1 (storeLE 1 (storeLE 1 (storeLE 1 heap
        (r 2 + 18446744073709551572#64) v0) (r 2 + 18446744073709551573#64) v1)
        (r 2 + 18446744073709551574#64) v2) (r 2 + 18446744073709551575#64) v3)
        (r 10 + BitVec.ofNat 64 (4 * i))
        (((readLE m (r 11 + BitVec.ofNat 64 (4 * i)) 4).setWidth 32).signExtend 64)) (r 10) j =
          limb m (r 11) j := by
    intro j lt
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
    · rw [← done j lt]
      simp only [limb, readMemory]
    · simp only [limb, readMemory, BitVec.ushiftRight_zero, narrow_signed, clip_four]
  induction k generalizing i u heap with
  | zero =>
    obtain rfl : i = 7 := count
    have code' := code .uintToArith
    rv_run code'
    rv_run code'
    rv_run code'
    rv_return
    refine ⟨trivial, ?_⟩
    rw [number_words _ _ 8, number_words _ _ 8]
    exact total_congr (copied (by decide) done)
  | succ k ih =>
    have code' := code .uintToArith
    rv_run code'
    have next : r 11 + 32#64 ≠ r 11 + (BitVec.ofNat 64 (4 * i) + 4#64) := by bv_omega
    rw [ite_eq_right next]
    refine ih (i := i + 1) (by omega) ‹_› ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals try rv_fact
    exact copied (by omega) done

set_option maxRecDepth 65536 in
/-- UintToArith256 writes the number to A0 that A1 points to. -/
theorem leads_uintToArith (host : Host p lib cell m) (code : Linked p CoreUintRV64.image m)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 4144#64, 4144))
    (dst : Owned p.readable p.writable 4 (r 10, 32)) (src : Shown p.readable 1 (r 11, 32))
    (one : Apart (r 2 - 4144#64, 4144) (r 10, 32)) (two : Apart (r 2 - 4144#64, 4144) (r 11, 32))
    (gap : Apart (r 10, 32) (r 11, 32)) :
    Leads p lib ⟨coreRV64UintToArithBase, r, m⟩
      (Returned ⟨coreRV64UintToArithBase, r, m⟩ [(r 10, 32), (r 2 - 4144#64, 4144)] fun q heap =>
        q 10 = r 10 ∧ number heap (r 10) 32 = number m (r 11) 32) := by
  have loop := @loop p lib cell m r host link stack dst src one two gap
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, cover⟩ := host
  have code' := code .uintToArith
  rv_run code'
  rv_call leads_clear (n := 32) (be := 4) cover with q heap changes ⟨result, zeros⟩
  have code' := code .uintToArith
  rv_run code' 54
  refine loop (i := 0) (k := 7) rfl ‹_› ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ (fun j no => absurd no (Nat.not_lt_zero j))
  all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain
