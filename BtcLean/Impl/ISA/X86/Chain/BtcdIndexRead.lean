import BtcLean.Impl.ISA.BlockImages.BtcdIndexAMD64
import BtcLean.Impl.ISA.X86.Chain.BtcdLock
import BtcLean.Impl.ISA.X86.Chain.Go.IndexAt

/-!
  # Reading btcd's block index

  Checked claims:
  * `leads_indexLookup`: `LookupNode` returns the node with the given hash. It
    returns nil if the index has no such node.
  * `leads_statusNow`: `NodeStatus` returns the status byte of a node.
  * `leads_indexStatus`: the same for a status that no function changes.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given IndexAt IndexView keyAt key_same)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {V : IndexView} {r : Nat → Word} {m : Memory}
  {g : Flags} {fs : Word} {f : List (BitVec 8) → Word} {n : Nat}

set_option maxRecDepth 65536 in
/-- `LookupNode` returns the node with the hash at RBX, or nil. -/
theorem leads_indexLookup (lib : IndexLibrary G V) (code : Linked G.p BtcdIndexAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 16), (r 0 + 40#64, 4)] [(r 3, 32)] (G.deep + 48) 0)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 16))
    (lock : Owned (reads G.p) (writes G.p) 4 (r 0 + 40#64, 4))
    (free : readLE m (r 0 + 40#64) 4 = 0#64) (index : IndexAt G.base V S (r 0) f n)
    (key : Shown (reads G.p) 1 (r 3, 32)) :
    Leads G.p G.lib ⟨btcdAMD64IndexLookupBase, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64IndexLookupBase, r, g, m, fs⟩ [(r 4 + 8#64, 16), (r 0 + 40#64, 4)] 0
        fun q heap => q 0 = f (keyAt m (r 3) 32) ∧ readLE heap (r 0 + 40#64) 4 = 0#64) := by
  have shown : Shown (reads G.p) _ _ := index.shown
  have own := index.own
  xgo_start 40
  xgo_run
  xgo_call lib.look index with q heap ⟨place, value⟩
  xgo_run
  xgo_return
  exact ⟨congrArg f (key_same (by region)), by simp only [readMemory]; decide⟩

set_option maxRecDepth 65536 in
/-- `NodeStatus` returns the status of a node, which other functions may change. -/
theorem leads_statusNow (code : Linked G.p BtcdIndexAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 16), (r 0 + 40#64, 4)] [(r 3 + 112#64, 1)]
      (G.deep + 48) 0)
    (lock : Owned (reads G.p) (writes G.p) 4 (r 0 + 40#64, 4))
    (free : readLE m (r 0 + 40#64) 4 = 0#64)
    (obj : Shown (reads G.p) 8 (r 0, 64))
    (shown : Shown (reads G.p) 1 (r 3 + 112#64, 1)) :
    Leads G.p G.lib ⟨btcdAMD64IndexStatusBase, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64IndexStatusBase, r, g, m, fs⟩ [(r 4 + 8#64, 16), (r 0 + 40#64, 4)] 0
        fun q heap => q 0 = readLE m (r 3 + 112#64) 1 ∧
          readLE heap (r 0 + 40#64) 4 = 0#64) := by
  xgo_start 40
  xgo_run
  xgo_return
  exact ⟨trivial, by simp only [readMemory]; decide⟩

set_option maxRecDepth 65536 in
/-- `NodeStatus` returns the status of a node. -/
theorem leads_indexStatus (code : Linked G.p BtcdIndexAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 16), (r 0 + 40#64, 4)] [] (G.deep + 48) 0)
    (lock : Owned (reads G.p) (writes G.p) 4 (r 0 + 40#64, 4))
    (free : readLE m (r 0 + 40#64) 4 = 0#64)
    (obj : Shown (reads G.p) 8 (r 0, 64))
    (shown : Shown (reads G.p) 1 (r 3 + 112#64, 1)) (own : Within S.I (r 3 + 112#64, 1)) :
    Leads G.p G.lib ⟨btcdAMD64IndexStatusBase, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64IndexStatusBase, r, g, m, fs⟩ [(r 4 + 8#64, 16), (r 0 + 40#64, 4)] 0
        fun q heap => q 0 = readLE S.start (r 3 + 112#64) 1 ∧
          readLE heap (r 0 + 40#64) 4 = 0#64) := by
  xgo_start 40
  xgo_run
  xgo_return
  exact ⟨trivial, by simp only [readMemory]; decide⟩

end BtcLean.Impl.ISA.X86.Chain
