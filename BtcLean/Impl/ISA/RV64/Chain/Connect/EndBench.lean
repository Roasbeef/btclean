import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyTools
import BtcLean.Impl.ISA.RV64.Chain.Connect.EndOpen
import BtcLean.Impl.ISA.RV64.Chain.Connect.EndParts
import BtcLean.Impl.ISA.RV64.Chain.NameRegs

/-!
# The clock and the log after the loop of `ConnectBlock`

Checked claims:

* `EndOpen.pointer`: the address of the manager stays at its place.
* `EndOpen.fresh`: the memory after stores to the stack and to the counters.
* `leads_endBench`: a call of the clock or of the log changes only the stack below the frame, and
  the log does not want a message.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (ChainParams ChainState ConnectContext)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H} {B : BestView V}
  {K : ScriptCaches p H} {r u w : Nat → Word} {a cell n c : Word} {pow : Consensus.PowParams}
  {s : ChainState} {b : BtcLean.Block} {e : Word × BlockHeader} {rest : Branch} {t : FlagTree}
  {F F' F'' T : List (Word × Nat)} {coins coins' : UtxoSet} {fees spent k len : Nat}
  {m mid heap out : Memory} {o : RunOwn} {site : ConnectSite B K r pow s b e rest n c t F m}
  {x y : Option Hash256} {post : State → Prop}

/-- The counters are an object of the caller. -/
theorem end_counters {q : Word × Nat} (part : Part q (n + 1696#64, 64)) : EndPlace r n q :=
  .inr ⟨_, .head _, part⟩

/-- A range in the stack of the called functions. -/
theorem end_calls {q : Word × Nat} (part : Part q (r 2 - 1051696#64, 1048592)) :
    EndPlace r n q := .inl (scratch_calls part)

/-- The counters are apart from the flags of the block and from the state for the verdict. -/
theorem ConnectSite.counters_apart (site : ConnectSite B K r pow s b e rest n c t F m)
    {q : Word × Nat} (part : Part q (n + 1696#64, 64)) :
    Apart q (r 11 + 104#64, 3) ∧ Apart q (r 12, 72) :=
  ⟨site.apart.2.mono part, site.apart.1.mono part⟩

/-- The manager's address is still at its place. -/
theorem EndOpen.pointer (now : EndOpen site lib cell x coins spent F' o len heap) :
    readLE heap (r 10 + 80#64) 8 = n :=
  (site.manager.first now.memory.over.same 8 (by decide)).trans site.pointer

/-- The memory after stores to the stack and to the counters. The state has no verdict yet. -/
theorem EndOpen.fresh (now : EndOpen site lib cell x coins spent F' o len heap)
    (ready : BlockReady p H pow b (r 11) (r 12) c heap) (stores : Changes T heap out)
    (same : Frozen p heap out)
    (parts : ∀ q ∈ T, (∃ z ∈ connectScratch r, Part q z) ∨ Part q (n + 1696#64, 64)) :
    EndOpen site lib cell x coins spent F' o len out ∧
      BlockReady p H pow b (r 11) (r 12) c out := by
  have parts' : ∀ q ∈ T, EndPlace r n q := fun q mem => (parts q mem).imp_right fun part =>
    ⟨_, .head _, part⟩
  have step := now.since stores parts'
  exact ⟨now.stores stores same parts', now.ready ready (now.through step same parts') same
    fun q mem => (parts q mem).imp_right site.counters_apart⟩

/-- A call of a function for the time measurements, and the rest of `ConnectBlock`. -/
theorem leads_endBench (f : BenchCall) (tools : EarlyTools B lib m) (regs : EarlyRegs r w)
    (now : EndOpen site lib cell x coins spent F' o len heap)
    (ready : BlockReady p H pow b (r 11) (r 12) c heap) (link : (w 1).toNat % 2 = 0)
    (arguments : f.Arguments w)
    (k : ∀ q out, EarlyRegs r q → Keeps CoreSha.saved q w → (f.asks = true → q 10 = 0#64) →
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
