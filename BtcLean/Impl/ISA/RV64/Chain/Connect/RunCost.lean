import BtcLean.Impl.ISA.RV64.Chain.Connect.LiteralLast
import BtcLean.Impl.ISA.RV64.Chain.Connect.Parts
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunRefused
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunSite
import BtcLean.Impl.ISA.RV64.Chain.SigOpCost

/-!
# The signature operations in the loop of `ConnectBlock`

Checked claims:

* `cost_small`: the cost of a transaction in a block has less than 34 bits.
* `runCost`: the function calls `GetTransactionSigOpCost` and adds the cost to the sum. It goes on
  exactly when the sum is within the limit.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State put readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus (ConnectContext maxBlockSigOpsCost)
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u : Nat → Word} {cell a b : Word} {C : ConnectContext} {K F F' : List (Word × Nat)}
  {coins : UtxoSet} {o : RunOwn} {spent len i fees cost total : Nat} {txs : List Tx} {tx : Tx}
  {spends : List Coin} {e : Word × BlockHeader} {rest : Branch} {m heap : Memory}

/-- The cost of a transaction is far below the limit of a machine word. -/
theorem cost_small (fit : TxFit tx) (flags : Script.Flags) (spends : List Coin) :
    tx.sigOpCost flags spends < 2 ^ 34 := by
  have one := fit.legacy
  have two := fit.hash spends
  have three := fit.witness flags spends
  unfold Tx.sigOpCost Consensus.witnessScaleFactor
  split <;> [skip; split] <;> omega

/-- The signed comparison with the limit. -/
private theorem small_limit {n : Nat} (small : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).toInt ≤ 80000 ↔ n ≤ maxBlockSigOpsCost := by
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [toNat_small (by omega)]; omega), toNat_small (by omega)]
  unfold maxBlockSigOpsCost
  omega

set_option maxRecDepth 65536 in
/-- The cost of the signature operations. -/
theorem runCost (cover : lib.Covers (heapLibrary H)) (access : AccessesCoins V lib m)
    (site : RunSite p lib r C K txs e rest b m) (fit : TxFit tx) (object : TxAt p a tx heap)
    (found : tx.inputCoins? coins = some spends)
    (all : ∃ k, V.room (r 14) m (k + total)) (few : spent + totalRoom V spends tx ≤ total)
    (under : cost ≤ maxBlockSigOpsCost)
    (now : RunState V lib cell r C K F m a i cost fees coins spent F' o len u heap) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 2296#64, u, heap⟩ fun t =>
      RunRefused V lib cell r C K F m total t ∧
          ¬cost + tx.sigOpCost C.flags spends ≤ maxBlockSigOpsCost ∨
        cost + tx.sigOpCost C.flags spends ≤ maxBlockSigOpsCost ∧
          t.pc = coreRV64ConnectBlockBase + 2328#64 ∧ ∃ F'',
            RunState V lib cell r C K F m a i (cost + tx.sigOpCost C.flags spends) fees coins
              (spent + totalRoom V spends tx) F'' o len t.regs t.mem := by
  have stack := site.stack
  obtain ⟨u2, u8, u9, u21, u24, u26, kept⟩ := id now.regs
  have slot := now.saved.mask
  have code' := connectChecks_loaded (now.saved.code .connectBlock)
  rv_run code'
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 2306#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; rv_fact
  have w10 : w 10 = a := by subst regs'; rv_fact
  have w11 : w 11 = r 14 := by subst regs'; rv_fact
  have w12 : w 12 = flagArgument C.flags := by subst regs'; rv_fact
  have regs : Keeps runKept w u := by
    subst regs'
    clear u2 u8 u9 u21 u24 u26 kept
    rv_keeps
  clear regs'
  have mine : H.Owned heap (r 2 - 1051696#64) 1051696 := now.memory.over.mine _ (.head _)
  have below : w 2 - 65760#64 = r 2 - 68880#64 := by rw [w2, BitVec.sub_sub]; rfl
  have same := now.memory.over.same
  have call : TotalSite V lib w C.flags tx coins spends F' heap := by
    refine ⟨⟨by rw [w1]; decide, ?_, ?_, ?_, w10 ▸ object, site.inverses.frozen same,
      w11 ▸ now.memory.over.view, found, ?_, fit.sigs⟩, w12, site.both, site.built.frozen same,
      fit.items, fit.legacy, fit.hash spends, fit.witness _ _, ?_⟩
    all_goals try rw [below]
    · region
    · exact taken_part mine (show Part (r 2 - 68880#64, 65760) _ by region)
    · exact fun f mem => (now.memory.over.away _ (.head _) f (List.mem_append_left _ mem)).mono_right
        (by region)
    · have := fit.many
      unfold largeLimit at this
      omega
    · rw [w11]
      exact now.memory.over.room all few
  refine leads_handed (leads_getTransactionSigOpCost now.saved.host now.saved.code now.saved.blocks
    cover (access.frozen same) call) now.saved.host.keep ?_
  rw [w1, below, w11]
  rintro q out top saved - ⟨q10, step, F'', grown, view⟩ still
  have parts : ∀ z ∈ [(r 2 - 68880#64, 65760)], (∃ y ∈ connectScratch r, Part z y) ∨
      ∃ y ∈ K, Part z y := List.forall_mem_singleton.mpr (.inl (scratch_calls (by region)))
  replace now := now.call site.off step still grown view parts (w := q) fun k mem =>
    (kept_call top saved k mem).trans (regs k mem)
  have small := cost_small fit C.flags spends
  generalize tx.sigOpCost C.flags spends = n at *
  clear step grown view parts kept u2 u8 u9 u21 u24 u26 slot mine below call top saved regs same
    w1 w2 w10 w11 w12 still code'
  obtain ⟨index, total', sum⟩ := id now.numbers
  obtain ⟨u2, u8, u9, u21, u24, u26, kept⟩ := id now.regs
  have code' := connectChecks_loaded (now.saved.code .connectBlock)
  rv_run code'
  have limit : maxBlockSigOpsCost = 80000 := rfl
  rw [← BitVec.ofNat_add, ite_congr (propext (small_limit (n := cost + n) (by omega)))
    (fun _ => rfl) fun _ => rfl]
  refine leads_pause (known := fun next => Changes [(r 2 - 3104#64, 8), (r 2 - 3072#64, 8),
    (r 2 - 2992#64, 8)] out next ∧ RunNumbers r i (cost + n) fees next)
      ⟨by region, by rv_fact, by rv_fact, by rv_fact⟩ ?_
  rintro next ⟨stores, numbers⟩
  have still := changes_frozen (p := p) stores (by rv_each ⟨by region, by region, by region⟩)
  clear u2 u8 u9 u21 u24 u26 kept index total' sum
  have after (w : Nat → Word) (kept : Keeps runKept w q) :=
    now.count stores still (now.regs.after kept) numbers
  refine leads_branch (fun yes => ?_) fun no => ?_
  · exact .done (.inr ⟨yes, rfl, F'', after _ (by rv_keeps)⟩)
  · replace now := after (put (put q 15 80000#64) 14 (BitVec.ofNat 64 (cost + n))) (by rv_keeps)
    have code' := connectChecks_loaded (now.saved.code .connectBlock)
    rv_run code'
    exact .done (.inl ⟨⟨.cost, rfl, a, i, _, fees, coins, _, F'', o, len, few, now, trivial⟩, no⟩)

end BtcLean.Impl.ISA.RV64.Chain
