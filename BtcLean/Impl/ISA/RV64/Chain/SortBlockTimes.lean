import BtcLean.Impl.ISA.RV64.Chain.BlockSort
import BtcLean.Impl.ISA.RV64.Chain.Stamp

/-!
  # The sort for block times in `validation.cpp` on RV64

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

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BlockSort
open Wide

variable {p : Permissions} {lib : Library} {cell : Word} {m : Memory} {r : Nat → Word} {b : Word}
  {w : Nat → Nat} {lo : Nat} {xs : List Nat}

set_option maxRecDepth 65536 in
/-- The first stage of the sort. The array lies between A0 and A1. -/
theorem leads_sortBlockTimesLoop (host : Host p lib cell m)
    (code : Linked p CoreHeaderRV64.image m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 8 (r 2 - 80#64, 80))
    (small : (r 11 - r 10).toInt ≤ (128#64).toInt) :
    Leads p lib ⟨coreRV64SortBlockTimesLoopBase, r, m⟩
      (Returned ⟨coreRV64SortBlockTimesLoopBase, r, m⟩ [(r 2 - 80#64, 80)] fun _ _ => True) := by
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := host
  have code' := code .sortBlockTimesLoop
  rv_run code'
  refine leads_branch (fun _ => ?_) fun no => absurd small no
  rv_run code'
  rv_run code'
  rv_return

set_option maxRecDepth 65536 in
/-- The function sorts the times from the index `lo` to the end of the array of
eleven places at `b`. -/
theorem leads_sortBlockTimes (host : Host p lib cell m) (code : Linked p CoreHeaderRV64.image m)
    (moves : lib.Covers (moveLibrary p)) (link : (r 1).toNat % 2 = 0) (space : Space p r b)
    (r10 : r 10 = b + BitVec.ofNat 64 (8 * lo)) (r11 : r 11 = b + 88#64) (few : lo < 11)
    (times : Times m b w lo 11) (small : ∀ j, w j < 2 ^ 32) :
    Leads p lib ⟨coreRV64SortBlockTimesBase, r, m⟩ (Told r m b lo (slots w lo 11)) := by
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _, _⟩ := host
  have ⟨stack, array, gap⟩ := space
  have code' := code .sortBlockTimes
  have size : b + 88#64 - (b + BitVec.ofNat 64 (8 * lo)) = BitVec.ofNat 64 (8 * (11 - lo)) := by
    clear * - few
    bv_omega
  have amount := eighth (n := 11 - lo) (by omega)
  have some : BitVec.ofNat 64 (11 - lo) ≠ 0#64 := by
    clear * - few
    bv_omega
  have start := times
  rv_run code'
  simp only [size, amount]
  rv_call leads_leadingZeros moves with q heap changes zeros
  clear zeros
  have fits : (b + 88#64 - (b + BitVec.ofNat 64 (8 * lo))).toInt ≤ (128#64).toInt := by
    rw [size, toInt_small (by omega), toInt_small (by omega)]
    omega
  have code' := code .sortBlockTimes
  rv_run code'
  rv_call leads_sortBlockTimesLoop host code with q' heap' changes' _
  clear fits
  have code' := code .sortBlockTimes
  rv_run code' 242
  refine leads_branch (fun _ => ?_) fun no => absurd ?_ no
  swap
  · rw [toInt_small (by omega)]
    omega
  have all : Changes [(r 2 - 4176#64, 4176)] m heap' := by region
  have times := start.keep all fun j le lt => clear_cons (by
    clear * - lt gap
    region) clear_nil
  by_cases one : lo = 10
  · subst one
    have other : b + 88#64 ≠ b + 80#64 := by
      clear * -
      bv_omega
    rv_run code' 174
    rw [ite_eq_right other]
    rv_run code' 174
    refine finish (cell := cell) link space ?_ times (fun j le lt => by omega) (.refl _)
    clear times start
    constructor <;> rv_fact
  · have other : b + BitVec.ofNat 64 (8 * lo) ≠ b + 88#64 := by
      clear * - few
      bv_omega
    have other' : b + BitVec.ofNat 64 (8 * (lo + 1)) ≠ b + 88#64 := by
      clear * - few one
      bv_omega
    have two := start (lo + 1) (by omega) (by omega)
    have zero := start lo (le_refl _) few
    have round : Round b (slots w lo 11) lo (lo + 1) w heap' :=
      ⟨times, fun j le lt => by omega, .refl _, small⟩
    have first := small lo
    have second := small (lo + 1)
    have up : BitVec.ofNat 64 (8 * lo) + 8#64 = BitVec.ofNat 64 (8 * (lo + 1)) := step_up 8 lo
    have up' : BitVec.ofNat 64 (8 * (lo + 1)) + 8#64 = BitVec.ofNat 64 (8 * (lo + 1 + 1)) :=
      step_up 8 (lo + 1)
    have more : lo + 1 + 1 < 11 → More p lib cell r m b (slots w lo 11) lo (lo + 1 + 1) :=
      fun lt => rounds link space moves (by omega) lt
    clear times small start
    rv_run code' 174
    rw [ite_eq_right other.symm]
    rv_run code' 174
    simp only [up]
    rw [ite_eq_right other'.symm]
    rv_run code' 270 314
    simp only [up']
    refine leads_branch (fun less => ?_) fun more' => ?_
    · rw [toInt_small (by omega), toInt_small (by omega)] at less
      refine upper (i := lo + 1) link space ?_ (Nat.lt_succ_self lo) (by omega) round (by omega)
        ?_ ?_ ?_ ?_ more
      · clear round one two zero up up' more
        constructor <;> rv_fact
      all_goals rv_fact
    · rw [toInt_small (by omega), toInt_small (by omega)] at more'
      refine lower (i := lo + 1) link space moves ?_ (Nat.lt_succ_self lo) (by omega) round
        (by omega) ?_ ?_ ?_ ?_ ?_ more
      · clear round one two zero up up' more
        constructor <;> rv_fact
      all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain
