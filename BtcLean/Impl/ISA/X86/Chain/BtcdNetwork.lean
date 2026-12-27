import BtcLean.Impl.ISA.BlockImages.BtcdContextAMD64
import BtcLean.Impl.ISA.X86.Chain.BtcdNode
import BtcLean.Impl.ISA.RV64.Chain.Go.NetworkAt

/-!
  # The network parameters of a BlockChain in btcd on x86-64

  The header checks read the parameters through the interface ChainCtx. Its
  methods for a BlockChain return fields of the object.

  Checked claims:
  * `leads_chainParams`: the result points to the parameters of the network.
  * `leads_chainInterval`: the result is the number of blocks in a period.
  * `leads_chainMinTimespan`, `leads_chainMaxTimespan`: the results are the limits
    of the duration of a period.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given NetworkAt ParamsAt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {p : PowParams}
  {f g : Flags} {fs : Word}

/-- ChainParams returns the pointer to the parameters. -/
theorem leads_chainParams (code : Linked G.p BtcdContextAMD64.image m)
    (ready : Ready G S r m [] [] 0 0) (net : NetworkAt G.base S (r 0) p) :
    Leads G.p G.lib ⟨btcdAMD64ChainParamsBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64ChainParamsBase, r, f, m, fs⟩ [] 0 fun q _ =>
        ParamsAt G.base S (q 0) p) := by
  have own := net.field
  have shown : Shown (reads G.p) 8 (r 0, 128) := net.shown
  have params := net.params
  xgo_leaf
  xgo_run
  xgo_return
  exact params

/-- BlocksPerRetarget returns the length of a period. -/
theorem leads_chainInterval (code : Linked G.p BtcdContextAMD64.image m)
    (ready : Ready G S r m [] [] 0 0) (net : NetworkAt G.base S (r 0) p) :
    Leads G.p G.lib ⟨btcdAMD64ChainIntervalBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64ChainIntervalBase, r, f, m, fs⟩ [] 0 fun q _ =>
        q 0 = BitVec.ofNat 64 p.interval) := by
  have own := net.own
  have shown : Shown (reads G.p) 8 (r 0, 128) := net.shown
  have interval := net.interval
  xgo_leaf
  xgo_run
  xgo_return
  rw [narrow_ofNat, wide_small (lt_trans net.few (by decide))]

/-- MinRetargetTimespan returns the least duration of a period. -/
theorem leads_chainMinTimespan (code : Linked G.p BtcdContextAMD64.image m)
    (ready : Ready G S r m [] [] 0 0) (net : NetworkAt G.base S (r 0) p) :
    Leads G.p G.lib ⟨btcdAMD64ChainMinTimespanBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64ChainMinTimespanBase, r, f, m, fs⟩ [] 0 fun q _ =>
        q 0 = BitVec.ofNat 64 (p.targetTimespan / 4)) := by
  have own := net.own
  have shown : Shown (reads G.p) 8 (r 0, 128) := net.shown
  have least := net.least
  xgo_leaf
  xgo_run
  xgo_return

/-- MaxRetargetTimespan returns the largest duration of a period. -/
theorem leads_chainMaxTimespan (code : Linked G.p BtcdContextAMD64.image m)
    (ready : Ready G S r m [] [] 0 0) (net : NetworkAt G.base S (r 0) p) :
    Leads G.p G.lib ⟨btcdAMD64ChainMaxTimespanBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64ChainMaxTimespanBase, r, f, m, fs⟩ [] 0 fun q _ =>
        q 0 = BitVec.ofNat 64 (p.targetTimespan * 4)) := by
  have own := net.own
  have shown : Shown (reads G.p) 8 (r 0, 128) := net.shown
  have most := net.most
  xgo_leaf
  xgo_run
  xgo_return

end BtcLean.Impl.ISA.X86.Chain
