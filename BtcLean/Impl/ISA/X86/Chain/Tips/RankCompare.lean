import BtcLean.Impl.ISA.RV64.Chain.Tips.RankAt
import BtcLean.Impl.ISA.X86.Chain.WorkCompare

/-!
  # The comparison of two ranks in Core on x86-64

  Checked claims:
  * `leads_rankCompare`: `CBlockIndexWorkComparator` compares the ranks of two entries.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (RankAt Ranks flag)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {fs a b : Word} {m : Memory} {r : Nat → Word}
  {f : Flags} {R : Ranks}

/-- `CBlockIndexWorkComparator` returns whether the entry `a` comes before the entry `b`. -/
theorem leads_rankCompare (host : Host p lib fs) (header : Linked p CoreHeaderAMD64.image m)
    (uint : Linked p CoreUintAMD64.image m) (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 88#64, 88)) (top : Shown (reads p) 8 (r 4, 8))
    (one : RankAt (user p) R a m) (two : RankAt (user p) R b m)
    (first : Apart (r 4 - 88#64, 88) (a + 40#64, 104))
    (second : Apart (r 4 - 88#64, 88) (b + 40#64, 104)) (r6 : r 6 = a) (r2 : r 2 = b) :
    Leads p lib ⟨coreAMD64WorkCompareBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64WorkCompareBase, r, f, m, fs⟩ [(r 4 - 88#64, 88)] fun q _ =>
        (q 0).setWidth 8 = (flag (decide (R.Less a b))).setWidth 8) := by
  subst r6 r2
  refine (leads_workCompare host header uint link df stack top one.shown two.shown first
    second).mono ?_
  intro s back
  exact { back with
    out := by rw [back.out, decide_eq_decide.mpr (one.before two)] }

end BtcLean.Impl.ISA.X86.Chain
