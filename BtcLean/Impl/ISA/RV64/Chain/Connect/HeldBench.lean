import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyBench
import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyHeld

/-!
# Calls for the time measurements in the second part of `ConnectBlock`

Checked claims:

* `leads_heldBench`: such a call keeps everything that the function needs before its loop.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (ChainState)
open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H} {B : BestView V}
  {K : ScriptCaches p H} {r w : Nat → Word} {cell n c : Word} {pow : Consensus.PowParams}
  {s : ChainState} {b : BtcLean.Block} {e : Word × BlockHeader} {rest : Branch} {t : FlagTree}
  {F F' G : List (Word × Nat)} {x : Option Hash256} {y : Hash256} {spent : Nat} {m heap : Memory}
  {post : State → Prop}

/-- A call of a function for the time measurements, and the rest of `ConnectBlock`. -/
theorem leads_heldBench (f : BenchCall) (tools : EarlyTools B lib m)
    {site : ConnectSite B K r pow s b e rest n c t F m} (regs : EarlyRegs r w)
    (held : EarlyHeld r c y w heap) (now : EarlyOpen site lib cell x spent F' G heap)
    (link : (w 1).toNat % 2 = 0) (arguments : f.Arguments w)
    (k : ∀ q out, EarlyRegs r q → EarlyHeld r c y q out → Keeps CoreSha.saved q w →
      (f.asks = true → q 10 = 0#64) → Changes [(r 2 - 19504#64, 16384)] heap out →
      EarlyOpen site lib cell x spent F' G out → Leads p lib ⟨w 1, q, out⟩ post) :
    Leads p lib ⟨f.base, w, heap⟩ post := by
  refine leads_earlyBench f tools regs now link arguments ?_
  intro q out regs₁ kept answer stores still _
  obtain ⟨-, held, now⟩ := now.returned regs held (regs₁.u2.trans regs.u2.symm) kept stores still
    (by simpa using .inl (by region))
  exact k q out regs₁ held kept answer stores now

end BtcLean.Impl.ISA.RV64.Chain
