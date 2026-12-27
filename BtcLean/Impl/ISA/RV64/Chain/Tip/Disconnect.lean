import BtcLean.Impl.ISA.RV64.Chain.Tip.UndoDone

/-!
  # Core's `DisconnectTip` on RV64

  Checked claims:
  * `leads_disconnectTip`: `DisconnectTip` takes the tip from the active chain and returns true.
  * `disconnect_removes`: this is what `ActivateBestChainStep` needs from it.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {C : TipRest H} {K : ChainPlace}
  {T : TipPlace} {cell d e : Word} {c most : Nat} {m0 m : Memory} {r : Nat → Word} {i : Stage}
  {V : ChainView} {R ts : List (Word × Nat)} {xs : List Word}

/-- `DisconnectTip` removes the last block of the active chain from the set of coins, writes the
coins, saves the transactions of the block, and makes the entry before the tip the new tip. -/
theorem leads_disconnectTip (entry : UndoEntry p lib H C K T cell c most m0 r m i V R ts xs d e) :
    Performs p lib H C.idle K (undoRoom c most) 1048576 V R (verdictParts T.verdict ts)
      coreRV64DisconnectTipBase r m (Undone p H K T.verdict i V (xs ++ [d])) := by
  have total : undoRoom c most = units 168 + 24 * c + most * c := rfl
  refine leads_undoOpen entry fun u heap s regs u10 block live state => ?_
  have ⟨⟨host, _⟩, _⟩ := state.base entry.ready.later
  have nonzero : s ≠ 0#64 := host.live (by region)
  refine leads_undoBlank entry state block live nonzero regs u10
    fun u heap regs u1 u10 u11 u12 blank state live => ?_
  refine leads_undoRead entry state regs u1 u10 u11 u12 blank live fun u heap regs u9 state => ?_
  refine leads_undoCheck entry state regs u9 (by omega) fun u heap regs u9 state => ?_
  refine leads_undoMerge entry state regs u9 (by omega) fun u heap cs regs shell state => ?_
  refine leads_undoShell entry state regs shell fun u heap regs state => ?_
  refine leads_undoFlush entry state regs (by omega) rfl fun u heap g us regs good state => ?_
  refine leads_undoPool entry state regs (by omega) rfl rfl fun u heap w k regs le state => ?_
  refine leads_undoTip entry state regs (by omega) rfl fun u heap W regs active alike state => ?_
  refine leads_undoTell entry state regs (by omega) nonzero fun u heap regs state => ?_
  exact leads_undoDone entry state regs (by omega) good active alike

/-- This is what a step of the chain activation needs from `DisconnectTip`. Each of its calls may
cost `total` units of the room. -/
theorem disconnect_removes {total k : Nat} (host : TipHost p lib H T cell m0)
    (calls : UndoCalls p lib H C K T m0 c most) (enough : undoRoom c most ≤ total)
    (ready : CallReady p H C.idle K m0 total 1048576 ⟨k, true, 0⟩ V R (verdictParts T.verdict ts)
      r m)
    (state : r 10 = K.state) (verdict : r 11 = T.verdict) (pool : r 12 = T.pool)
    (reason : VerdictAt p H T.verdict 0#64 0#64 ts m) (active : V.active = xs ++ [d, e])
    (old : d ∈ K.known) (tip : e ∈ K.known) (link : K.tree.prev e = d) :
    Performs p lib H C.idle K total 1048576 V R (verdictParts T.verdict ts)
      coreRV64DisconnectTipBase r m fun q i' V' _ E' heap => q 10 ≠ 0#64 ∧ i' = ⟨k, true, 0⟩ ∧
        V'.active = xs ++ [d] ∧ Alike K V V' ∧ ∃ ts, E' = verdictParts T.verdict ts ∧
          VerdictAt p H T.verdict 0#64 0#64 ts heap := by
  have entry : UndoEntry p lib H C K T cell c most m0 r m ⟨k, true, 0⟩ V R ts xs d e :=
    { host with
      calls := calls
      ready := { ready with room := room_less ready.room enough }
      state := state
      verdict := verdict
      pool := pool
      stage := rfl
      reason := reason
      active := active
      old := old
      tip := tip
      link := link }
  refine (leads_disconnectTip entry).mono fun s ⟨back, keeps, i', V', R', E', step⟩ =>
    ⟨back, keeps, i', V', R', E', { step with moved := step.moved.less enough }⟩

end BtcLean.Impl.ISA.RV64.Chain
