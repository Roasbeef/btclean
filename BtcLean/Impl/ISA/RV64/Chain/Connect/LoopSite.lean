import BtcLean.Impl.ISA.RV64.Chain.Connect.BlockCount
import BtcLean.Impl.ISA.RV64.Chain.Connect.ConnectSite
import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyFlags
import BtcLean.Impl.ISA.RV64.Chain.Connect.RuleFits
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunSite
import BtcLean.Impl.ISA.RV64.Chain.Connect.StepsFit
import BtcLean.Impl.ISA.RV64.Chain.Connect.WideCaches

/-!
# The arguments of the loop from the arguments of `ConnectBlock`

Checked claims:

* `witness_p2sh`: the script flags of a main network block have the script hash rules if they have
  the witness rules.
* `ConnectSite.loop`: a block that passes `CheckBlock` and the weight limit meets the conditions of
  the loop.
* `StepsFit.wide`: the conditions for the transactions do not depend on the other ranges.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (ChainParams ChainState ConnectContext checkBlockRule)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H} {B : BestView V}
  {K : ScriptCaches p H} {r : Nat → Word} {n c : Word} {pow : Consensus.PowParams}
  {s : ChainState} {b : BtcLean.Block} {e : Word × BlockHeader} {rest : Branch} {t : FlagTree}
  {F S : List (Word × Nat)} {m : Memory} {C : ConnectContext} {after left : Nat} {coins : UtxoSet}
  {txs : List Tx}

/-- The witness rules come with the script hash rules. -/
theorem witness_p2sh (height : Nat) (hash : Hash256) :
    (ChainParams.mainnet.scriptFlags.blockScriptFlags height hash).witness = true →
      (ChainParams.mainnet.scriptFlags.blockScriptFlags height hash).p2sh = true :=
  Consensus.ScriptFlagParams.blockScriptFlags_p2sh_of_witness _ (by decide) height hash

/-- The conditions of the loop. -/
theorem ConnectSite.loop (site : ConnectSite B K r pow s b e rest n c t F m)
    (pass : checkBlockRule.check b = true) (weight : b.WeightWithinLimit)
    (built : Built p lib emptyWitnessGuard m) :
    RunSite p lib r (mainContext s b) b.txs.val e rest (readLE m (r 11 + 80#64) 8) m where
  link := site.link
  stack := site.stack
  block := site.ready.txs
  start := rfl
  few := by
    have := (checked_count pass).2
    unfold largeLimit at this
    omega
  fits := block_fits pass weight
  branch := site.branch
  tip := site.tip
  some := site.some
  low := site.low
  tall := by
    change s.headers.length = rest.length
    rw [← site.chain, Branch.headers, List.length_map]
  previous := site.chain.symm
  both := witness_p2sh _ _
  inverses := site.ready.inverses
  money := site.ready.money
  option := site.option
  manager := site.manager
  built := built

/-- The conditions for the transactions do not depend on the other ranges. -/
theorem StepsFit.wide {m₁ : Memory} (h : StepsFit V K C after left coins txs) :
    StepsFit V (K.wide S m₁) C after left coins txs := by
  induction txs generalizing left coins with
  | nil => exact h
  | cons tx txs ih =>
    refine ⟨h.1, fun spends found => ?_⟩
    obtain ⟨rest, fit, more⟩ := h.2 spends found
    exact ⟨rest, ⟨fit.low, fit.covers, fit.fresh, fit.room⟩, ih more⟩

end BtcLean.Impl.ISA.RV64.Chain
