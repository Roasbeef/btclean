import BtcLean.Impl.ISA.RV64.Chain.MoveLibrary
import BtcLean.Impl.ISA.RV64.Chain.TimeArray

/-!
  # The block move of the insertion sort on RV64

  If the next element is the smallest so far, the sort moves the whole sorted
  part up by one element with `memmove`.

  Checked claims:
  * `leads_moveTimes`: the call opens a gap at the start of the sorted part and
    keeps the elements behind it.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {lib : Library} {m : Memory} {u : Nat → Word} {b : Word}
  {w : Nat → Nat} {lo i : Nat}

private theorem part (j d : Nat) (fit : j + d ≤ 11) :
    (BitVec.ofNat 64 (8 * j) - 0#64).toNat + 8 * d ≤ 88 := by
  rw [BitVec.sub_zero, toNat_small (by omega)]
  omega

private theorem owned (array : Owned p.readable p.writable 8 (b, 88)) (j d : Nat)
    (fit : j + d ≤ 11) :
    Owned p.readable p.writable 8 (b + BitVec.ofNat 64 (8 * j), 8 * d) := by
  have inside := part j d fit
  refine ⟨⟨aligned_of At.add At.base array.aligned (by decide) (by decide) ?_,
    span_of At.add At.base inside array.read⟩, span_of At.add At.base inside array.write⟩
  rw [show (0 : Word) = 0#64 from rfl, BitVec.sub_zero, toNat_small (by omega)]
  omega

/-- A call of `memmove` for the elements from `lo` to `i`. -/
theorem leads_moveTimes (moves : lib.Covers (moveLibrary p)) (link : (u 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (u 2 - 4096#64, 4096))
    (array : Owned p.readable p.writable 8 (b, 88)) (gap : Apart (u 2 - 4096#64, 4096) (b, 88))
    (u10 : u 10 = b + BitVec.ofNat 64 (8 * (lo + 1))) (u11 : u 11 = b + BitVec.ofNat 64 (8 * lo))
    (u12 : u 12 = BitVec.ofNat 64 (8 * (i - lo))) (left : lo < i) (high : i < 11)
    (times : Times m b w lo 11) :
    Leads p lib ⟨398800#64, u, m⟩
      (Returned ⟨398800#64, u, m⟩ [(b, 88), (u 2 - 4096#64, 4096)] fun _ heap =>
        ∀ j, lo < j → j < 11 →
          readLE heap (b + BitVec.ofNat 64 (8 * j)) 8 = BitVec.ofNat 64 (opened w lo i j)) := by
  have src := owned array lo (i - lo) (by omega)
  have dst := owned array (lo + 1) (i - lo) (by omega)
  have inside (j d : Nat) (fit : j + d ≤ 11) : Part (b + BitVec.ofNat 64 (8 * j), 8 * d) (b, 88) :=
    part_of At.add At.base (part j d fit)
  have call := leads_move (m := m) (r := u) (n := 8 * (i - lo)) (al := 8) (be := 8) moves link stack
    u12 (by omega) (by rw [u11]; exact src.toShown) (by rw [u10]; exact dst)
    (by rw [u11]; exact gap.mono_right (inside _ _ (by omega)))
    (by rw [u10]; exact gap.mono_right (inside _ _ (by omega)))
  refine call.mono fun t back => ?_
  obtain ⟨back, changes, _, copy⟩ := back
  simp only at changes copy
  rw [u10] at changes copy
  rw [u11] at copy
  refine ⟨back, ?_, times.move (by decide) (Nat.le_of_lt left) high copy fun j above lt => ?_⟩
  · exact changes_call Changes.refl changes
      (parts_cons (inside _ _ (by omega)) (.head _) (parts_cons Part.refl (.tail _ (.head _))
        parts_nil))
  · refine read_changes changes (clear_cons ?_ (clear_cons ?_ clear_nil))
    · refine apart_of At.add At.add ?_ ?_ <;> clear * - above lt left <;> bv_omega
    · exact gap.mono_right (inside j 1 (by omega))

end BtcLean.Impl.ISA.RV64.Chain
