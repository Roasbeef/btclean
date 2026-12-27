import BtcLean.Impl.ISA.RV64.Chain.Connect.CellLoop
import BtcLean.Impl.ISA.RV64.Chain.Connect.LiteralLast
import BtcLean.Impl.ISA.RV64.Chain.Connect.Parts
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunRefused
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunSite
import BtcLean.Impl.ISA.RV64.Chain.SequenceLocks

/-!
# The relative locks in the loop of `ConnectBlock`

Checked claims:

* `runLocks`: the function calls `SequenceLocks` with the heights of the spent coins. It goes on
  exactly when the block is above the relative locks of the transaction.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus (ConnectContext sequenceLocks)
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u : Nat → Word} {cell a b : Word} {C : ConnectContext} {K : ScriptCaches p H}
  {F F' : List (Word × Nat)}
  {coins : UtxoSet} {o : RunOwn} {spent i fees cost total : Nat} {txs : List Tx} {tx : Tx}
  {spends : List Coin} {e : Word × BlockHeader} {rest : Branch} {m heap : Memory}

set_option maxRecDepth 65536 in
/-- The check of the relative locks. -/
theorem runLocks (moves : lib.Covers (moveLibrary p)) (site : RunSite p lib r C txs e rest b m)
    (object : TxAt p a tx heap) (size : spends.length = tx.body.inputs.val.length)
    (low : ∀ coin ∈ spends, coin.provenance.height ≤ C.height) (few : spent ≤ total)
    (state : EmptyState p H (txState r) heap)
    (cells : CellsHold o.heights (heightsOf spends) spends.length heap)
    (now : RunState V lib cell r C K F m a i cost fees coins spent F' o spends.length u heap) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 2226#64, u, heap⟩ fun t =>
      RunRefused V lib cell r C K F m total t ∧
          ¬sequenceLocks C.enforce tx.body (heightsOf spends) C.height C.previous = true ∨
        sequenceLocks C.enforce tx.body (heightsOf spends) C.height C.previous = true ∧
          t.pc = coreRV64ConnectBlockBase + 2262#64 ∧ EmptyState p H (txState r) t.mem ∧
            RunState V lib cell r C K F m a i cost fees coins spent F' o spends.length t.regs
              t.mem := by
  have stack := site.stack
  obtain ⟨u2, u8, u9, u21, u24, u26, kept⟩ := id now.regs
  have slot := now.saved.heights
  have locks := now.saved.locks
  have code' := connectChecks_loaded (now.saved.code .connectBlock)
  rv_run code'
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 2256#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; rv_fact
  have w10 : w 10 = a := by subst regs'; rv_fact
  have w11 : w 11 = if C.enforce then 1#64 else 0#64 := by subst regs'; rv_fact
  have w12 : w 12 = r 2 - 2176#64 := by subst regs'; rv_fact
  have w13 : w 13 = r 13 := by subst regs'; rv_fact
  have regs : Keeps runKept w u := by
    subst regs'
    clear u2 u8 u9 u21 u24 u26 kept
    rv_keeps
  clear regs'
  have same : (heightsOf spends).length = spends.length := List.length_map _
  have mine : H.Owned heap (r 2 - 1051696#64) 1051696 := now.memory.over.mine _ (.head _)
  have table := RunState.table (hs := heightsOf spends) (by rwa [same]) (by rwa [same])
  have block : Part (o.heights, 4 * (heightsOf spends).length) o.heightBlock := .head (by
    have := now.memory.heights.fit
    omega)
  have away {x : Word} {n : Nat} (part : Part (x, n) (r 2 - 1051696#64, 1051696)) :
      Apart (x, n) (o.heights, 4 * (heightsOf spends).length) :=
    (((now.memory.over.away _ (.head _) _ (List.mem_append_right _ (.head _))).mono
      block).mono_right part).symm
  have below : w 2 - 4688#64 = r 2 - 7808#64 := by rw [w2, BitVec.sub_sub]; rfl
  have call := leads_sequenceLocks (r := w) (enforce := C.enforce) now.saved.host now.saved.code
    now.saved.headers moves (site.inverses.frozen now.memory.over.same) (by rw [w1]; decide)
    (by rw [below]; region) (w10 ▸ object) (by rw [w11]; cases C.enforce <;> rfl)
    (w12 ▸ table) (by rw [below, w12]; region) (by rw [below]; exact away (by region))
    (same.trans size) (site.branch.frozen now.memory.over.same) (w13.trans site.tip) site.some
    (fun h mem => by
      obtain ⟨coin, inside, rfl⟩ := List.mem_map.mp mem
      exact (low coin inside).trans_eq site.tall) site.low
  refine leads_after call now.saved.host.keep ?_
  rw [w1, below, ← site.tall, ← site.previous, same]
  intro q out top saved stores answer still
  have parts : ∀ z ∈ [(r 2 - 7808#64, 4688)], ∃ y ∈ connectScratch r, Part z y :=
    List.forall_mem_singleton.mpr (scratch_calls (by region))
  have copy : Copy heap out (txState r) (txState r) 72 := changes_copy stores (by
    rw [same] at away
    rv_each ⟨show Apart _ (r 2 - 496#64, 72) by region, (away txState_part).symm⟩)
  replace now := now.cells_changed (T := [_]) stores still parts fun k mem =>
    (kept_call top saved k mem).trans (regs k mem)
  replace state := state.copied copy (taken_part (now.memory.over.mine _ (.head _)) txState_part)
  have code' := connectChecks_loaded (now.saved.code .connectBlock)
  clear stores copy parts call table block away below mine kept u2 u8 u9 u21 u24 u26 slot locks
  rv_run code'
  by_cases ok : sequenceLocks C.enforce tx.body (heightsOf spends) C.height C.previous = true
  · rw [ite_eq_left ok]
    refine leads_branch (fun no => absurd no (by decide)) fun _ => ?_
    exact .done (.inr ⟨ok, rfl, state, now⟩)
  · rw [ite_eq_right ok]
    refine leads_branch (fun _ => ?_) fun no => absurd rfl no
    rv_run code'
    exact .done (.inl ⟨⟨.locks, rfl, a, i, cost, fees, coins, spent, F', o, spends.length, few, now,
      state⟩, ok⟩)

end BtcLean.Impl.ISA.RV64.Chain
