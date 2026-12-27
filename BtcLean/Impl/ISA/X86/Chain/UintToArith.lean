import BtcLean.Impl.ISA.BlockImages.CoreUintAMD64
import BtcLean.Impl.ISA.Symbolic.Number
import BtcLean.Impl.ISA.X86.Chain.Host

/-!
  # From a hash to a number in Core on x86-64

  UintToArith256 clears the result and copies eight words of four bytes.

  Checked claims:
  * `leads_uintToArith`: the result is the number whose little-endian bytes
    are the hash.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {fs : Word} {m : Memory} {r : Nat → Word} {f : Flags}

set_option maxRecDepth 65536 in
private theorem loop (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 24#64, 24)) (top : Shown (reads p) 8 (r 4, 8))
    (dst : Owned (reads p) (writes p) 1 (r 7, 32)) (src : Shown (reads p) 1 (r 6, 32))
    (one : Apart (r 4 - 24#64, 24) (r 7, 32)) (two : Apart (r 4 - 24#64, 24) (r 6, 32))
    (gap : Apart (r 7, 32) (r 6, 32)) (back : Apart (r 7, 32) (r 4, 8))
    {i k : Nat} (count : i + k = 7) {u : Nat → Word} {g : Flags}
    {heap : Memory} (code : Linked p CoreUintAMD64.image heap)
    (u0 : u 0 = r 7) (u2 : u 2 = BitVec.ofNat 64 (4 * i)) (u4 : u 4 = r 4 - 24#64)
    (u6 : u 6 = r 6) (kept : Keeps [3, 5, 12, 13, 14, 15, 48] u r)
    (sg : readLE heap (r 4 - 16#64) 8 = readLE m (fs + 40#64) 8)
    (changes : Changes [(r 7, 32), (r 4 - 24#64, 24)] m heap)
    (done : ∀ j < i, limb heap (r 7) j = limb m (r 6) j) :
    Leads p lib ⟨coreAMD64UintToArithBase + 48#64, u, g, heap, fs⟩
      (Returned saved ⟨coreAMD64UintToArithBase, r, f, m, fs⟩ [(r 7, 32), (r 4 - 24#64, 24)]
        fun q heap => q 0 = r 7 ∧ number heap (r 7) 32 = number m (r 6) 32) := by
  obtain ⟨guard, guardFixed, keep, _⟩ := host
  have copied {i : Nat} {heap : Memory} (small : i < 8)
      (done : ∀ j < i, limb heap (r 7) j = limb m (r 6) j) : ∀ j < i + 1,
      limb (storeLE 4 heap (r 7 + BitVec.ofNat 64 (4 * i))
        (readLE m (r 6 + BitVec.ofNat 64 (4 * i)) 4)) (r 7) j = limb m (r 6) j := by
    intro j lt
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
    · rw [← done j lt]
      simp only [limb, readMemory]
    · simp only [limb, readMemory, BitVec.ushiftRight_zero, clip_four]
  induction k generalizing i u g heap with
  | zero =>
    obtain rfl : i = 7 := count
    have code' := code .uintToArith
    x_run code'
    x_run code'
    x_run code'
    x_return
    refine ⟨trivial, ?_⟩
    rw [number_words _ _ 8, number_words _ _ 8]
    exact total_congr (copied (by decide) done)
  | succ k ih =>
    have code' := code .uintToArith
    x_run code'
    have next : BitVec.ofNat 64 (4 * i) + 4#64 ≠ 32#64 := by bv_omega
    rw [ite_eq_right next]
    refine ih (i := i + 1) (by omega) ‹_› ?_ ?_ ?_ ?_ ?_ ?_ ?_ (copied (by omega) done)
    all_goals x_fact

set_option maxRecDepth 65536 in
/-- UintToArith256 writes the number to RDI that RSI points to. -/
theorem leads_uintToArith (host : Host p lib fs) (code : Linked p CoreUintAMD64.image m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 24#64, 24)) (top : Shown (reads p) 8 (r 4, 8))
    (dst : Owned (reads p) (writes p) 1 (r 7, 32)) (src : Shown (reads p) 1 (r 6, 32))
    (one : Apart (r 4 - 24#64, 24) (r 7, 32)) (two : Apart (r 4 - 24#64, 24) (r 6, 32))
    (gap : Apart (r 7, 32) (r 6, 32)) (back : Apart (r 7, 32) (r 4, 8)) :
    Leads p lib ⟨coreAMD64UintToArithBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64UintToArithBase, r, f, m, fs⟩ [(r 7, 32), (r 4 - 24#64, 24)]
        fun q heap => q 0 = r 7 ∧ number heap (r 7) 32 = number m (r 6) 32) := by
  have loop := @loop p lib fs m r f host link df stack top dst src one two gap back
  obtain ⟨guard, guardFixed, keep, _⟩ := host
  have code' := code .uintToArith
  x_run code' 48
  refine loop (i := 0) (k := 7) rfl ‹_› ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (fun j no => absurd no (Nat.not_lt_zero j))
  all_goals x_fact

end BtcLean.Impl.ISA.X86.Chain
