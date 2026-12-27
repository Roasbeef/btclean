import BtcLean.Impl.ISA.RV64.Chain.Stamp
import BtcLean.Impl.ISA.X86.Chain.BlockSort

/-!
  # The sort for block times in `validation.cpp` on x86-64

  `ContextualCheckBlockHeader` and `ContextualCheckBlock` call `std::sort` on the
  times of up to eleven blocks. The first stage of `std::sort` does nothing for
  so few elements, see `SortTimes`. The second is the insertion sort of
  `BlockSort`.

  Checked claims:
  * `leads_sortBlockTimesLoop`: for at most 128 bytes the first stage leaves the
    array unchanged.
  * `leads_sortBlockTimes`: the function sorts an array of at least one and at
    most eleven times.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Times Round slots eighth)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BlockSort
open Wide

variable {p : Permissions} {lib : Library} {fs b : Word} {m : Memory} {r : Nat → Word} {f : Flags}
  {w : Nat → Nat} {lo : Nat} {xs : List Nat}

set_option maxRecDepth 65536 in
/-- The first stage of the sort. The array lies between RDI and RSI. -/
theorem leads_sortBlockTimesLoop (host : Host p lib fs)
    (code : Linked p CoreHeaderAMD64.image m) (link : Canonical (readLE m (r 4) 8))
    (df : Forward r) (stack : Owned (reads p) (writes p) 8 (r 4 - 56#64, 56))
    (top : Shown (reads p) 8 (r 4, 8)) (small : (r 6 - r 7).toInt ≤ (128#64).toInt) :
    Leads p lib ⟨coreAMD64SortBlockTimesLoopBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64SortBlockTimesLoopBase, r, f, m, fs⟩ [(r 4 - 56#64, 56)]
        fun _ _ => True) := by
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .sortBlockTimesLoop
  x_run code'
  refine leads_branch (fun _ => ?_) fun no => absurd small no
  x_run code'
  x_run code'
  x_return

set_option maxRecDepth 65536 in
/-- The function sorts the times from the index `lo` to the end of the array of
eleven places at `b`. -/
theorem leads_sortBlockTimes (host : Host p lib fs) (code : Linked p CoreHeaderAMD64.image m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r) (space : Space p r b)
    (r7 : r 7 = b + BitVec.ofNat 64 (8 * lo)) (r6 : r 6 = b + 88#64) (few : lo < 11)
    (times : Times m b w lo 11) (small : ∀ j, w j < 2 ^ 32) :
    Leads p lib ⟨coreAMD64SortBlockTimesBase, r, f, m, fs⟩
      (Told r f m fs b lo (slots w lo 11)) := by
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have ⟨stack, top, array, gap⟩ := space
  have code' := code .sortBlockTimes
  have size : b + 88#64 - (b + BitVec.ofNat 64 (8 * lo)) = BitVec.ofNat 64 (8 * (11 - lo)) := by
    clear * - few
    bv_omega
  have amount := eighth (n := 11 - lo) (by omega)
  have start := times
  x_run code'
  have fits : (b + 88#64 - (b + BitVec.ofNat 64 (8 * lo))).toInt ≤ (128#64).toInt := by
    rw [size, toInt_small (by omega), toInt_small (by omega)]
    omega
  x_call leads_sortBlockTimesLoop host code with q heap' changes' _
  clear fits
  have code' := code .sortBlockTimes
  x_run code' 272
  rw [size]
  refine leads_branch (fun _ => ?_) fun no => absurd ?_ no
  swap
  · rw [toInt_small (by omega)]
    omega
  have all : Changes [(r 4 - 4184#64, 4184)] m heap' := by region
  have times := start.keep all fun j le lt => clear_cons (by
    clear * - lt gap
    region) clear_nil
  have here : b + 88#64 ≠ b + BitVec.ofNat 64 (8 * lo) := by
    clear * - few
    bv_omega
  x_run code' 272
  refine leads_branch (fun none => absurd none here) fun _ => ?_
  by_cases one : lo = 10
  · subst one
    x_run code' 272
    refine finish host link space ?_ times (fun j le lt => by omega) (.refl _)
    clear times start size
    constructor <;> x_fact
  · have other : b + 88#64 ≠ b + BitVec.ofNat 64 (8 * (lo + 1)) := by
      clear * - few one
      bv_omega
    have round : Round b (slots w lo 11) lo (lo + 1) w heap' :=
      ⟨times, fun j le lt => by omega, .refl _, small⟩
    have up : BitVec.ofNat 64 (8 * lo) + 8#64 = BitVec.ofNat 64 (8 * (lo + 1)) := step_up 8 lo
    clear times small start size
    x_run code' 272 374
    simp only [up]
    refine leads_branch (fun none => absurd none other) fun _ => ?_
    x_run code' 374
    refine rounds host link space (Nat.lt_succ_self lo) (by omega) _ _ _ _ ?_ round ?_ ?_
    · clear round
      constructor <;> x_fact
    all_goals x_fact

end BtcLean.Impl.ISA.X86.Chain
