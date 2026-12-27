import BtcLean.Impl.ISA.X86.Chain.Tip.UndoBlank
import BtcLean.Impl.ISA.X86.Chain.Tip.UndoCheck
import BtcLean.Impl.ISA.X86.Chain.Tip.UndoDone
import BtcLean.Impl.ISA.X86.Chain.Tip.UndoFlush
import BtcLean.Impl.ISA.X86.Chain.Tip.UndoOpen
import BtcLean.Impl.ISA.X86.Chain.Tip.UndoPool
import BtcLean.Impl.ISA.X86.Chain.Tip.UndoTip

/-!
  # Core's `DisconnectTip` on x86-64

  Checked claims:
  * `leads_disconnectTip`: `DisconnectTip` takes the tip from the active chain and returns true.
  * `disconnect_removes`: this is what `ActivateBestChainStep` needs from it.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding callStack CallReady TipHost UndoCalls UndoEntry TipRun
  TipState TipReady TipTurns TipDoes TipCalls
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {C : TipRest H}
  {K : ChainPlace} {T : TipPlace} {fs d e : Word} {r : Nat → Word} {g : Flags}
  {m0 m : Memory} {c most : Nat} {i : Stage} {V : ChainView} {R ts : List (Word × Nat)}
  {xs : List Word}

/-- `DisconnectTip` removes the last block of the active chain from the set of coins, writes the
coins, saves the transactions of the block, and makes the entry before the tip the new tip. -/
theorem leads_disconnectTip (entry : UndoEntry p lib H C K T fs c most m0 r m i V R ts xs d e) :
    Performs p lib H C.idle K (undoRoom c most) 1048576 V R (verdictParts T.verdict ts)
      coreAMD64DisconnectTipBase r g m fs (Undone p H K T.verdict i V (xs ++ [d])) := by
  have total : undoRoom c most = units 168 + 24 * c + most * c := rfl
  have small : units 128 ≤ units 168 := by decide
  refine leads_undoOpen entry
    fun u g heap s u4 u5 u12 u15 u0 df one two block live away state => ?_
  have ⟨⟨host, _⟩, _⟩ := state.base entry.ready.later
  have nonzero : s ≠ 0#64 := host.live (by region)
  refine leads_undoBlank entry state block live nonzero away u4 u5 u12 u15 u0 df one two
    fun u g heap u4 u7 u6 u2 kept back state live blank => ?_
  refine leads_undoRead entry state kept u4 u7 u6 u2 back blank live
    fun u g heap u4 u13 kept state => ?_
  refine leads_undoCheck entry state kept u4 u13 (by omega)
    fun u g heap u4 u13 kept state => ?_
  refine leads_undoFlush entry state kept u4 u13 (by omega)
    fun u g heap us u4 u13 good kept state => ?_
  refine leads_undoPool entry state kept u4 u13 (by omega) rfl rfl
    fun u g heap z w k u4 u14 kept le state => ?_
  refine leads_undoTip entry state kept u4 (by omega) rfl
    fun u g heap W u4 u14' kept active alike state => ?_
  refine leads_undoTell entry state kept u4 (by omega) nonzero
    fun u g heap u4 u14'' kept state => ?_
  exact leads_undoDone entry state kept u4 (by omega) (by rwa [u14'', u14', u14]) active alike

/-- This is what a step of the chain activation needs from `DisconnectTip`. Each of its calls may
cost `total` units of the room. -/
theorem disconnect_removes {total k : Nat} (host : TipHost p lib H T fs m0)
    (calls : UndoCalls p lib H C K T fs m0 c most) (enough : undoRoom c most ≤ total)
    (ready : CallReady p H C.idle K m0 total 1048576 ⟨k, true, 0⟩ V R (verdictParts T.verdict ts)
      r m)
    (state : r 7 = K.state) (verdict : r 6 = T.verdict) (pool : r 2 = T.pool)
    (reason : VerdictAt (user p) H T.verdict 0#64 0#64 ts m) (active : V.active = xs ++ [d, e])
    (old : d ∈ K.known) (tip : e ∈ K.known) (link : K.tree.prev e = d) :
    Performs p lib H C.idle K total 1048576 V R (verdictParts T.verdict ts)
      coreAMD64DisconnectTipBase r g m fs fun q i' V' _ E' heap =>
        (q 0).setWidth 8 ≠ 0#8 ∧ i' = ⟨k, true, 0⟩ ∧ V'.active = xs ++ [d] ∧ Alike K V V' ∧
          ∃ ts, E' = verdictParts T.verdict ts ∧
            VerdictAt (user p) H T.verdict 0#64 0#64 ts heap := by
  have entry : UndoEntry p lib H C K T fs c most m0 r m ⟨k, true, 0⟩ V R ts xs d e :=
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

end BtcLean.Impl.ISA.X86.Chain
