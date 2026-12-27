import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyReady
import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyRegs
import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyTools

/-!
# The clock and the log before the loop of `ConnectBlock`

Checked claims:

* `leads_earlyBench`: such a call changes only the stack below the frame, and the log does not want
  a message.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (ChainState)
open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H} {B : BestView V}
  {K : ScriptCaches p H} {r w : Nat → Word} {cell n c : Word} {pow : Consensus.PowParams}
  {s : ChainState} {b : BtcLean.Block} {e : Word × BlockHeader} {rest : Branch} {t : FlagTree}
  {F F' G : List (Word × Nat)} {coins : UtxoSet} {spent : Nat} {m heap : Memory}
  {post : State → Prop}

/-- A call of a function for the time measurements, and the rest of `ConnectBlock`. -/
theorem leads_earlyBench (f : BenchCall) (tools : EarlyTools B lib m)
    (site : ConnectSite B K r pow s b e rest n c t F m) (regs : EarlyRegs r w)
    (now : EarlyState V lib cell r K (connectOutside r n) F m coins spent F' G heap)
    (ready : BlockReady p H pow b (r 11) (r 12) c heap) (link : (w 1).toNat % 2 = 0)
    (arguments : f.Arguments w)
    (k : ∀ q out, EarlyRegs r q → Keeps CoreSha.saved q w → (f.asks = true → q 10 = 0#64) →
      Changes [(r 2 - 19504#64, 16384)] heap out → Frozen p heap out →
      EarlyState V lib cell r K (connectOutside r n) F m coins spent F' G out →
      BlockReady p H pow b (r 11) (r 12) c out → Leads p lib ⟨w 1, q, out⟩ post) :
    Leads p lib ⟨f.base, w, heap⟩ post := by
  have stack := site.stack
  have below : w 2 - 16384#64 = r 2 - 19504#64 := by rw [regs.u2, BitVec.sub_sub]; rfl
  have call := leads_bench (r := w) (m := heap) f tools.bench link (by rw [below]; region) arguments
  refine leads_after call now.saved.host.keep ?_
  rw [below]
  intro q out top kept stores answer still
  obtain ⟨now, ready⟩ := site.stores now ready stores still (by
    simpa using early_calls (by region))
  exact k q out (regs.after (by rv_keeps)) kept answer stores still now ready

end BtcLean.Impl.ISA.RV64.Chain
