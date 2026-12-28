import BtcLean.Impl.ISA.BlockImages.BtcdIndexRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdIndexRead
import BtcLean.Impl.ISA.RV64.Chain.Go.TreeAt
import BtcLean.Impl.ISA.Symbolic.ByteStrings

/-!
  # btcd's LookupNode on RV64

  Checked claims:
  * `leads_btcdFindNode`: `LookupNode` returns the node of a hash.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {V : IndexView} {r : Nat → Word} {m : Memory}
  {f : List (BitVec 8) → Word} {n : Nat} {H : Hash256}

/-- `LookupNode` returns the node of a hash. -/
theorem leads_btcdFindNode (lib : IndexLibrary G V) (code : Linked G.p BtcdIndexRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 16), (r 10 + 40#64, 4)] [(r 11, 32)] (G.deep + 48) 0)
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 16))
    (lock : Owned G.p.readable G.p.writable 4 (r 10 + 40#64, 4))
    (free : readLE m (r 10 + 40#64) 4 = 0#64) (index : IndexAt G V S (r 10) f n)
    (key : Shown G.p.readable 1 (r 11, 32)) (bytes : Symbolic.Bytes m (r 11) H.bytes) :
    Leads G.p G.lib ⟨btcdRV64IndexLookupBase, r, m⟩
      (Returned G ⟨btcdRV64IndexLookupBase, r, m⟩ [(r 2 + 8#64, 16), (r 10 + 40#64, 4)] 0
        fun q heap => q 10 = f (hashKey H) ∧ readLE heap (r 10 + 40#64) 4 = 0#64) := by
  rw [← hashKey_at bytes]
  exact leads_indexLookup lib code ready spill lock free index key

end BtcLean.Impl.ISA.RV64.Chain
