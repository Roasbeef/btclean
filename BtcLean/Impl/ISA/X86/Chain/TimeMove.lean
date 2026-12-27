import BtcLean.Impl.ISA.RV64.Chain.TimeArray
import BtcLean.Impl.ISA.X86.Chain.ByteLibrary

/-!
  # The block move of the insertion sort on x86-64

  If the next element is the smallest so far, the sort moves the whole sorted
  part up by one element with `memmove`.

  Checked claims:
  * `leads_moveTimes`: the call opens a gap at the start of the sorted part and
    keeps the elements behind it.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Times opened)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {lib : Library} {fs : Word} {m : Memory} {u : Nat → Word} {f : Flags}
  {b : Word} {w : Nat → Nat} {lo i : Nat}

private theorem part (j d : Nat) (fit : j + d ≤ 11) :
    (BitVec.ofNat 64 (8 * j) - 0#64).toNat + 8 * d ≤ 88 := by
  rw [BitVec.sub_zero, toNat_small (by omega)]
  omega

private theorem owned (array : Owned (reads p) (writes p) 8 (b, 88)) (j d : Nat)
    (fit : j + d ≤ 11) :
    Owned (reads p) (writes p) 8 (b + BitVec.ofNat 64 (8 * j), 8 * d) := by
  have inside := part j d fit
  refine ⟨⟨aligned_of At.add At.base array.aligned (by decide) (by decide) ?_,
    span_of At.add At.base inside array.read⟩, span_of At.add At.base inside array.write⟩
  rw [show (0 : Word) = 0#64 from rfl, BitVec.sub_zero, toNat_small (by omega)]
  omega

/-- A call of `memmove` for the elements from `lo` to `i`. -/
theorem leads_moveTimes (cover : lib.Covers (byteLibrary p)) (link : Canonical (readLE m (u 4) 8))
    (df : Forward u) (stack : Owned (reads p) (writes p) 16 (u 4 - 4104#64, 4104))
    (top : Shown (reads p) 8 (u 4, 8)) (array : Owned (reads p) (writes p) 8 (b, 88))
    (gap : Apart (u 4 - 4096#64, 4104) (b, 88))
    (u7 : u 7 = b + BitVec.ofNat 64 (8 * (lo + 1))) (u6 : u 6 = b + BitVec.ofNat 64 (8 * lo))
    (u2 : u 2 = BitVec.ofNat 64 (8 * (i - lo))) (left : lo < i) (high : i < 11)
    (times : Times m b w lo 11) :
    Leads p lib ⟨369216#64, u, f, m, fs⟩
      (Returned saved ⟨369216#64, u, f, m, fs⟩ [(b, 88), (u 4 - 4096#64, 4096)] fun _ heap =>
        ∀ j, lo < j → j < 11 →
          readLE heap (b + BitVec.ofNat 64 (8 * j)) 8 = BitVec.ofNat 64 (opened w lo i j)) := by
  have src := owned array lo (i - lo) (by omega)
  have dst := owned array (lo + 1) (i - lo) (by omega)
  have inside (j d : Nat) (fit : j + d ≤ 11) : Part (b + BitVec.ofNat 64 (8 * j), 8 * d) (b, 88) :=
    part_of At.add At.base (part j d fit)
  have call := leads_move (m := m) (r := u) (f := f) (fs := fs) (n := 8 * (i - lo)) (al := 8)
    (be := 8) cover link df stack top u2 (by omega) (by rw [u6]; exact src.toShown)
    (by rw [u7]; exact dst) (by rw [u6]; exact gap.mono_right (inside _ _ (by omega)))
    (by rw [u7]; exact gap.mono_right (inside _ _ (by omega)))
  refine call.mono fun t back => ?_
  obtain ⟨pc, top, kept, tls, df, changes, _, copy⟩ := back
  simp only at changes copy
  rw [u7] at changes copy
  rw [u6] at copy
  refine ⟨pc, top, kept, tls, df, ?_,
    times.move (by decide) (Nat.le_of_lt left) high copy fun j above lt => ?_⟩
  · exact changes_call Changes.refl changes
      (parts_cons (inside _ _ (by omega)) (.head _) (parts_cons Part.refl (.tail _ (.head _))
        parts_nil))
  · refine read_changes changes (clear_cons ?_ (clear_cons ?_ clear_nil))
    · refine apart_of At.add At.add ?_ ?_ <;> clear * - above lt left <;> bv_omega
    · exact (gap.mono (part_of At.base At.base (by simp))).mono_right (inside j 1 (by omega))

end BtcLean.Impl.ISA.X86.Chain
