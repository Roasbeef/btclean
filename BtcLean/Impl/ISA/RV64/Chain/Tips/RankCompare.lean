import BtcLean.Impl.ISA.RV64.Chain.Tips.RankAt
import BtcLean.Impl.ISA.RV64.Chain.WorkCompare

/-!
  # The comparison of two ranks in Core on RV64

  Checked claims:
  * `leads_rankCompare`: `CBlockIndexWorkComparator` compares the ranks of two entries.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {cell a b : Word} {m : Memory} {r : Nat → Word}
  {R : Ranks}

/-- `CBlockIndexWorkComparator` returns whether the entry `a` comes before the entry `b`. -/
theorem leads_rankCompare (host : Host p lib cell m) (header : Linked p CoreHeaderRV64.image m)
    (uint : Linked p CoreUintRV64.image m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 96#64, 96)) (one : RankAt p R a m)
    (two : RankAt p R b m) (first : Apart (r 2 - 96#64, 96) (a + 40#64, 104))
    (second : Apart (r 2 - 96#64, 96) (b + 40#64, 104)) (r11 : r 11 = a) (r12 : r 12 = b) :
    Leads p lib ⟨coreRV64WorkCompareBase, r, m⟩
      (Returned ⟨coreRV64WorkCompareBase, r, m⟩ [(r 2 - 96#64, 96)] fun q _ =>
        q 10 = flag (decide (R.Less a b))) := by
  subst r11 r12
  refine (leads_workCompare host header uint link stack one.shown two.shown first second).mono ?_
  rintro s ⟨back, changes, result⟩
  refine ⟨back, changes, result.trans ?_⟩
  rw [decide_eq_decide.mpr (one.before two)]

end BtcLean.Impl.ISA.RV64.Chain
