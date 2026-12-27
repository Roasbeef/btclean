import BtcLean.Impl.ISA.BlockImages.BtcdContextRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdNode
import BtcLean.Impl.ISA.RV64.Chain.Go.NetworkAt

/-!
  # The network parameters of a BlockChain in btcd on RV64

  The header checks read the parameters through the interface ChainCtx. Its
  methods for a BlockChain return fields of the object.

  Checked claims:
  * `leads_chainParams`: the result points to the parameters of the network.
  * `leads_chainInterval`: the result is the number of blocks in a period.
  * `leads_chainMinTimespan`, `leads_chainMaxTimespan`: the results are the limits
    of the duration of a period.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {p : PowParams}

/-- ChainParams returns the pointer to the parameters. -/
theorem leads_chainParams (code : Linked G.p BtcdContextRV64.image m)
    (ready : Ready G S r m [] [] 0 0) (net : NetworkAt G S (r 10) p) :
    Leads G.p G.lib ⟨btcdRV64ChainParamsBase, r, m⟩
      (Returned G ⟨btcdRV64ChainParamsBase, r, m⟩ [] 0 fun q _ =>
        ParamsAt G S (q 10) p) := by
  have own := net.field
  have shown := net.shown
  have params := net.params
  go_leaf
  go_run
  go_return
  exact params

/-- BlocksPerRetarget returns the length of a period. -/
theorem leads_chainInterval (code : Linked G.p BtcdContextRV64.image m)
    (ready : Ready G S r m [] [] 0 0) (net : NetworkAt G S (r 10) p) :
    Leads G.p G.lib ⟨btcdRV64ChainIntervalBase, r, m⟩
      (Returned G ⟨btcdRV64ChainIntervalBase, r, m⟩ [] 0 fun q _ =>
        q 10 = BitVec.ofNat 64 p.interval) := by
  have own := net.own
  have shown := net.shown
  have interval := net.interval
  go_leaf
  go_run
  go_return
  exact height_signed net.few

/-- MinRetargetTimespan returns the least duration of a period. -/
theorem leads_chainMinTimespan (code : Linked G.p BtcdContextRV64.image m)
    (ready : Ready G S r m [] [] 0 0) (net : NetworkAt G S (r 10) p) :
    Leads G.p G.lib ⟨btcdRV64ChainMinTimespanBase, r, m⟩
      (Returned G ⟨btcdRV64ChainMinTimespanBase, r, m⟩ [] 0 fun q _ =>
        q 10 = BitVec.ofNat 64 (p.targetTimespan / 4)) := by
  have own := net.own
  have shown := net.shown
  have least := net.least
  go_leaf
  go_run
  go_return

/-- MaxRetargetTimespan returns the largest duration of a period. -/
theorem leads_chainMaxTimespan (code : Linked G.p BtcdContextRV64.image m)
    (ready : Ready G S r m [] [] 0 0) (net : NetworkAt G S (r 10) p) :
    Leads G.p G.lib ⟨btcdRV64ChainMaxTimespanBase, r, m⟩
      (Returned G ⟨btcdRV64ChainMaxTimespanBase, r, m⟩ [] 0 fun q _ =>
        q 10 = BitVec.ofNat 64 (p.targetTimespan * 4)) := by
  have own := net.own
  have shown := net.shown
  have most := net.most
  go_leaf
  go_run
  go_return

end BtcLean.Impl.ISA.RV64.Chain
