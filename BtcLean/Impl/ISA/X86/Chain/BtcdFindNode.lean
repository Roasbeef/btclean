import BtcLean.Impl.ISA.RV64.Chain.Go.TreeAt
import BtcLean.Impl.ISA.X86.Chain.BtcdIndexRead

/-!
  # btcd's LookupNode on x86-64

  Checked claims:
  * `leads_btcdFindNode`: `LookupNode` returns the node of a hash in memory.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given IndexAt IndexView hashKey hashKey_at)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {V : IndexView} {r : Nat → Word} {m : Memory} {fs : Word}
  {g : Flags} {f : List (BitVec 8) → Word} {n : Nat} {H : Hash256}

/-- `LookupNode` returns the node of a hash. -/
theorem leads_btcdFindNode (lib : IndexLibrary G V) (code : Linked G.p BtcdIndexAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 16), (r 0 + 40#64, 4)] [(r 3, 32)] (G.deep + 48) 0)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 16))
    (lock : Owned (reads G.p) (writes G.p) 4 (r 0 + 40#64, 4))
    (free : readLE m (r 0 + 40#64) 4 = 0#64) (index : IndexAt G.base V S (r 0) f n)
    (key : Shown (reads G.p) 1 (r 3, 32)) (bytes : Symbolic.Bytes m (r 3) H.bytes) :
    Leads G.p G.lib ⟨btcdAMD64IndexLookupBase, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64IndexLookupBase, r, g, m, fs⟩ [(r 4 + 8#64, 16), (r 0 + 40#64, 4)] 0
        fun q heap => q 0 = f (hashKey H) ∧ readLE heap (r 0 + 40#64) 4 = 0#64) := by
  rw [← hashKey_at bytes]
  exact leads_indexLookup lib code ready spill lock free index key

end BtcLean.Impl.ISA.X86.Chain
