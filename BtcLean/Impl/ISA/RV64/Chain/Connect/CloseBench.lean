import BtcLean.Impl.ISA.RV64.Chain.Connect.CleanupRegs
import BtcLean.Impl.ISA.RV64.Chain.Connect.EndBench

/-!
# Calls of the clock and of the log near the end of `ConnectBlock`

Checked claims:

* `leads_closeBench`: such a call changes only the stack below the frame, and the log does not want
  a message.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (ChainParams ChainState ConnectContext)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H} {B : BestView V}
  {K : ScriptCaches p H} {r w : Nat → Word} {cell n c : Word} {pow : Consensus.PowParams}
  {s : ChainState} {b : BtcLean.Block} {e : Word × BlockHeader} {rest : Branch} {t : FlagTree}
  {F F' : List (Word × Nat)} {coins : UtxoSet} {spent len : Nat} {m heap : Memory} {o : RunOwn}
  {site : ConnectSite B K r pow s b e rest n c t F m} {x : Option Hash256} {post : State → Prop}

/-- A call of a function for the time measurements, when only the stack pointer of the function is
known. -/
theorem leads_closeBench (f : BenchCall) (tools : EarlyTools B lib m) (regs : CleanupRegs r w)
    (now : EndOpen site lib cell x coins spent F' o len heap)
    (ready : BlockReady p H pow b (r 11) (r 12) c heap) (link : (w 1).toNat % 2 = 0)
    (arguments : f.Arguments w)
    (k : ∀ q out, CleanupRegs r q → Keeps CoreSha.saved q w → (f.asks = true → q 10 = 0#64) →
      Changes [(r 2 - 19504#64, 16384)] heap out →
      EndOpen site lib cell x coins spent F' o len out →
      BlockReady p H pow b (r 11) (r 12) c out → Leads p lib ⟨w 1, q, out⟩ post) :
    Leads p lib ⟨f.base, w, heap⟩ post := by
  have stack := site.stack
  have below : w 2 - 16384#64 = r 2 - 19504#64 := by rw [regs.u2, BitVec.sub_sub]; rfl
  have call := leads_bench (r := w) (m := heap) f tools.bench link (by rw [below]; region) arguments
  refine leads_after call now.saved.host.keep ?_
  rw [below]
  intro q out top kept stores answer still
  obtain ⟨now, ready⟩ := now.fresh ready stores still
    (List.forall_mem_singleton.mpr (.inl (scratch_calls (by region))))
  exact k q out (regs.after (by rv_keeps)) kept answer stores now ready

end BtcLean.Impl.ISA.RV64.Chain
