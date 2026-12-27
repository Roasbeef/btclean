import BtcLean.Impl.ISA.BlockImages.BtcdDeploymentRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.BulkBarrier
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic

/-!
  # The write barrier for a copied structure on RV64

  The compiler calls `wbMove` before it copies a structure with pointers to the heap. The
  source can lie where a function puts its results. This is also the place where a called
  function may save its arguments, so the proof must show that `wbMove` does not do that.

  Checked claims:
  * `leads_barrierMove`: `wbMove` changes nothing that its caller relies on.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {n k : Nat}

set_option maxRecDepth 65536 in
/-- `wbMove` notes the pointers of the object at X11 and of the structure at X12, which will
replace it. X10 has their type. -/
theorem leads_barrierMove (bulk : BulkBarrier G) (code : Linked G.p BtcdDeploymentRV64.image m)
    (ready : Ready G S r m [] [(r 11, n), (r 12, n)] (G.deep + 40) 0)
    (own : Within S.I (r 10, 48)) (size : readLE S.start (r 10) 8 = BitVec.ofNat 64 n)
    (some : readLE S.start (r 10 + 8#64) 8 = BitVec.ofNat 64 k) (le : k ≤ n) (even : k % 8 = 0)
    (few : n ≤ 4096) (shown : Shown G.p.readable 8 (r 10, 48))
    (old : Shown G.p.readable 8 (r 11, n)) (new : Shown G.p.readable 8 (r 12, n)) :
    Leads G.p G.lib ⟨btcdRV64BarrierMoveBase, r, m⟩
      (Returned G ⟨btcdRV64BarrierMoveBase, r, m⟩ [] 0 fun _ _ => True) := by
  have now := ready.enter (n := 40) (d := G.deep) (by omega) (by decide) rfl
  have away := ready.frame (n := 40) (by omega)
  have frame := ready.stack.owned (n := 40) (by omega) (by decide)
  simp only [subLiteral, List.nil_append] at now away frame
  have skirts := now.skirts
  have still := now.world.still
  have thread := ready.thread
  have link := ready.link
  go_run
  go_call bulk.note _ _ _ n k with q heap ⟨⟩
  go_run
  go_return

end BtcLean.Impl.ISA.RV64.Chain
