import BtcLean.Impl.ISA.BlockImages.BtcdIndexRV64
import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdLock
import BtcLean.Impl.ISA.RV64.Chain.Go.IndexAt

/-!
  # Reading btcd's block index

  Checked claims:
  * `leads_indexLookup`: `LookupNode` returns the node with the given hash. It
    returns nil if the index has no such node.
  * `leads_statusNow`: `NodeStatus` returns the status byte of a node.
  * `leads_indexStatus`: the same for a status that no function changes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {V : IndexView} {r : Nat → Word} {m : Memory}
  {f : List (BitVec 8) → Word} {n : Nat}

set_option maxRecDepth 65536 in
/-- `LookupNode` returns the node with the hash at X11, or nil. -/
theorem leads_indexLookup (lib : IndexLibrary G V) (code : Linked G.p BtcdIndexRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 16), (r 10 + 40#64, 4)] [(r 11, 32)] (G.deep + 48) 0)
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 16))
    (lock : Owned G.p.readable G.p.writable 4 (r 10 + 40#64, 4))
    (free : readLE m (r 10 + 40#64) 4 = 0#64) (index : IndexAt G V S (r 10) f n)
    (key : Shown G.p.readable 1 (r 11, 32)) :
    Leads G.p G.lib ⟨btcdRV64IndexLookupBase, r, m⟩
      (Returned G ⟨btcdRV64IndexLookupBase, r, m⟩ [(r 2 + 8#64, 16), (r 10 + 40#64, 4)] 0
        fun q heap => q 10 = f (keyAt m (r 11) 32) ∧ readLE heap (r 10 + 40#64) 4 = 0#64) := by
  have shown := index.shown
  have own := index.own
  go_start 48
  go_run
  go_call lib.look index with q heap ⟨place, value⟩
  go_run
  go_return
  exact ⟨congrArg f (key_same (by region)), by simp only [readMemory]; decide⟩

set_option maxRecDepth 65536 in
/-- `NodeStatus` returns the status of a node, which other functions may change. -/
theorem leads_statusNow (code : Linked G.p BtcdIndexRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 16), (r 10 + 40#64, 4)] [(r 11 + 112#64, 1)]
      (G.deep + 48) 0)
    (lock : Owned G.p.readable G.p.writable 4 (r 10 + 40#64, 4))
    (free : readLE m (r 10 + 40#64) 4 = 0#64)
    (obj : Shown G.p.readable 8 (r 10, 64))
    (shown : Shown G.p.readable 1 (r 11 + 112#64, 1)) :
    Leads G.p G.lib ⟨btcdRV64IndexStatusBase, r, m⟩
      (Returned G ⟨btcdRV64IndexStatusBase, r, m⟩ [(r 2 + 8#64, 16), (r 10 + 40#64, 4)] 0
        fun q heap => q 10 = readLE m (r 11 + 112#64) 1 ∧
          readLE heap (r 10 + 40#64) 4 = 0#64) := by
  go_start 48
  go_run
  go_return
  exact ⟨trivial, by simp only [readMemory]; decide⟩

set_option maxRecDepth 65536 in
/-- `NodeStatus` returns the status of a node. -/
theorem leads_indexStatus (code : Linked G.p BtcdIndexRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 16), (r 10 + 40#64, 4)] [] (G.deep + 48) 0)
    (lock : Owned G.p.readable G.p.writable 4 (r 10 + 40#64, 4))
    (free : readLE m (r 10 + 40#64) 4 = 0#64)
    (obj : Shown G.p.readable 8 (r 10, 64))
    (shown : Shown G.p.readable 1 (r 11 + 112#64, 1)) (own : Within S.I (r 11 + 112#64, 1)) :
    Leads G.p G.lib ⟨btcdRV64IndexStatusBase, r, m⟩
      (Returned G ⟨btcdRV64IndexStatusBase, r, m⟩ [(r 2 + 8#64, 16), (r 10 + 40#64, 4)] 0
        fun q heap => q 10 = readLE S.start (r 11 + 112#64) 1 ∧
          readLE heap (r 10 + 40#64) 4 = 0#64) := by
  go_start 48
  go_run
  go_return
  exact ⟨trivial, by simp only [readMemory]; decide⟩

end BtcLean.Impl.ISA.RV64.Chain
