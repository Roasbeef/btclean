import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyFit
import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyRead
import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyUnfit

/-!
  # Core's `ConnectTip` on RV64

  Checked claims:
  * `leads_connectTip`: `ConnectTip` connects the block of an entry to the tip and returns true, or
    marks the entry as a failed one and returns false.
  * `connect_connects`: this is what `ActivateBestChainStep` needs from it.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {C : TipRest H}
  {B : List TipBlock → TipRest H} {K : ChainPlace} {T : TipPlace}
  {fits : List Word → Word → Prop} {lang cell x y d e : Word}
  {c k z : Nat} {m0 m : Memory} {r : Nat → Word} {V : ChainView} {R ts : List (Word × Nat)}

/-- `ConnectTip` checks the block of the entry `e`, which comes after the tip. If the block fits the
coins, the entry is the new tip and the function returns true. Otherwise the entry is marked as a
failed one, the verdict has a code that does not ask for another copy of the block, and the function
returns false. -/
theorem leads_connectTip
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e) :
    Performs p lib H C.idle K (applyRoom c z) 1048576 V R (verdictParts T.verdict ts)
      coreRV64ConnectTipBase r m (Connected p H K T.verdict ⟨k, true, z⟩ V fits e) := by
  refine leads_applyFetch entry fun u heap b t n regs verdict real nonzero logger le state => ?_
  have later := (state.base entry.ready.later).2
  exact leads_applyCheck entry state later regs verdict logger (by unfold applyRoom; omega)
    (leads_applyFit entry le real) (leads_applyUnfit entry le nonzero)

/-- This is what a step of the chain activation needs from `ConnectTip`. Each of its calls may cost
`total` units of the room. -/
theorem connect_connects {total : Nat} (host : TipHost p lib H T cell m0)
    (text : Linked p CoreBlockRV64.image m0) (words : LogWords p m0)
    (calls : ApplyCalls p lib H C B K T fits m0 c) (logs : LogCalls p lib H C K T lang m0 c)
    (enough : units 168 + units largeLimit + 40 * c ≤ total)
    (ready : CallReady p H C.idle K m0 total 1048576 ⟨k, true, z⟩ V R
      (verdictParts T.verdict ts) r m)
    (state : r 10 = K.state) (verdict : r 11 = T.verdict) (new : r 12 = e) (trace : r 14 = T.trace)
    (pool : r 15 = T.pool) (reason : VerdictAt p H T.verdict 0#64 0#64 ts m)
    (last : V.active.getLast? = some d) (known : e ∈ K.known) (link : K.tree.prev e = d)
    (sound : Sound V.status e) (small : V.active.length + 1 < 2 ^ 31) (few : k ≤ 2 ^ 30)
    (short : 48 * (z + 1) ≤ largeLimit) (given : Shown p.readable 8 (r 13, 16))
    (taken : H.Owned m (r 13) 16)
    (clear : ∀ s ∈ callStack 1048576 r :: (verdictParts T.verdict ts ++ nodeParts K V R),
      Apart s (r 13, 16))
    (first : readLE m (r 13) 8 = x) (second : readLE m (r 13 + 8#64) 8 = y)
    (block : x = 0#64 ∧ y = 0#64 ∨ x = T.block ∧ y = T.control ∧ y ≠ 0#64 ∧ e = T.most) :
    Performs p lib H C.idle K total 1048576 V R (verdictParts T.verdict ts)
      coreRV64ConnectTipBase r m (Connected p H K T.verdict ⟨k, true, z⟩ V fits e) := by
  have cost : applyRoom c z ≤ total := by
    have := units_mono short
    unfold applyRoom
    omega
  have entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e :=
    { host with
      text := text
      words := words
      calls := calls
      logs := logs
      ready := { ready with room := room_less ready.room cost }
      state := state
      verdict := verdict
      entry := new
      trace := trace
      pool := pool
      reason := reason
      last := last
      known := known
      link := link
      sound := sound
      small := small
      few := few
      short := short
      given := given
      taken := taken
      clear := clear
      first := first
      second := second
      block := block }
  refine (leads_connectTip entry).mono fun s ⟨back, keeps, i', V', R', E', step⟩ =>
    ⟨back, keeps, i', V', R', E', { step with moved := step.moved.less cost }⟩

end BtcLean.Impl.ISA.RV64.Chain
