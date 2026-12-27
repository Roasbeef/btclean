import BtcLean.Impl.ISA.RV64.Chain.MostWork.BlockTree
import BtcLean.Impl.ISA.RV64.Chain.Tips.RankAt

/-!
  # An entry of the block tree in the memory of Core on RV64

  Checked claims:
  * `TreeEntryAt.copied`: an entry survives a step that changes no field, or only its status.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The entry at `e` has the fixed fields that `E` tells and the status `x`. -/
structure TreeEntryAt (p : Permissions) (E : BlockTree) (x e : Word) (m : Memory) : Prop where
  /-- The program may read the entry. -/
  shown : Shown p.readable 8 (e, 152)
  /-- It may write the status. -/
  own : Owned p.readable p.writable 4 (e + 88#64, 4)
  /-- The entry of the previous block. -/
  prev : readLE m (e + 8#64) 8 = E.prev e
  /-- The height. -/
  height : readLE m (e + 24#64) 4 = E.height e
  /-- The number of transactions. -/
  txs : readLE m (e + 80#64) 8 = E.txs e
  /-- The status. -/
  status : readLE m (e + 88#64) 4 = x
  /-- The work and the arrival number. -/
  rank : RankAt p E.ranks e m

variable {p : Permissions} {E : BlockTree} {x y e : Word} {m heap : Memory}

/-- The entry survives a step that keeps the bytes before and behind the status. -/
theorem TreeEntryAt.copied (h : TreeEntryAt p E x e m) (front : Copy m heap e e 88)
    (back : Copy m heap (e + 92#64) (e + 92#64) 60) (status : readLE heap (e + 88#64) 4 = y) :
    TreeEntryAt p E y e heap := by
  obtain ⟨shown, own, prev, height, txs, _, rank⟩ := h
  refine ⟨shown, own, by rv_fact, by rv_fact, by rv_fact, status, rank.copied ?_ ?_⟩
  · exact copy_slice (o := 40) front (by decide)
  · have := copy_slice (o := 48) (k := 4) back (by decide)
    rwa [BitVec.add_assoc] at this

end BtcLean.Impl.ISA.RV64.Chain
