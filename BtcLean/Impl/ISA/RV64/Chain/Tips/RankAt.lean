import BtcLean.Impl.ISA.RV64.Chain.Since
import BtcLean.Impl.ISA.RV64.Chain.Tips.Ranks

/-!
  # The rank of a block index entry in memory

  Checked claims:
  * `RankAt.before`: two entries in memory are in the order of their ranks.
  * `RankAt.copied`: an entry keeps its rank if its work and its arrival number stay.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The entry at `a` has the rank that `R` tells. The program may read it. -/
structure RankAt (p : Permissions) (R : Ranks) (a : Word) (m : Memory) : Prop where
  /-- The program may read the work, the arrival number and the bytes between them. -/
  shown : Shown p.readable 4 (a + 40#64, 104)
  /-- The work. -/
  work : number m (a + 40#64) 32 = R.work a
  /-- The arrival number. -/
  turn : sequence m a = R.turn a

variable {p : Permissions} {R : Ranks} {a b : Word} {m heap : Memory}

/-- Two entries in memory are in the order of their ranks. -/
theorem RankAt.before (one : RankAt p R a m) (two : RankAt p R b m) :
    Before m a b ↔ R.Less a b := by
  rw [Before, Ranks.Less, one.work, two.work, one.turn, two.turn]

/-- An entry keeps its rank if its work and its arrival number stay. -/
theorem RankAt.copied (rank : RankAt p R a m) (work : Copy m heap (a + 40#64) (a + 40#64) 32)
    (turn : Copy m heap (a + 140#64) (a + 140#64) 4) : RankAt p R a heap := by
  refine ⟨rank.shown, ?_, ?_⟩
  · rw [← rank.work, work.number]
  · rw [← rank.turn, sequence, sequence, show readLE heap (a + 140#64) 4 = readLE m (a + 140#64) 4
      by rv_fact]

end BtcLean.Impl.ISA.RV64.Chain
