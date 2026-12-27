import BtcLean.Consensus.ConnectSteps
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunRound
import BtcLean.Impl.ISA.RV64.Chain.Connect.StepsFit

/-!
# The loop of `ConnectBlock`

Checked claims:

* `runRest`: from a transaction after the coinbase on, the function reaches the code for a rejection
  only if a rule of `TxsPass` fails for the rest of the block. Else all these rules hold, and the
  function has applied the transactions to the view.
* `runLoop`: the same for the whole block.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus (ConnectContext TxsPass blockFees blockSigOpCost)
open CoreSpend (Data)
open Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u : Nat → Word} {cell b : Word} {C : ConnectContext} {K : ScriptCaches p H}
  {F : List (Word × Nat)} {coins : UtxoSet} {total left after next i fees cost : Nat}
  {txs : List Tx} {made : List (List Coin)} {e : Word × BlockHeader} {rest : Branch}
  {m heap : Memory}

/-- The rounds for the transactions after the coinbase. -/
theorem runRest (tools : RunTools V K lib r C m) (site : RunSite p lib r C txs e rest b m)
    (plain : ∀ j (lt : j < txs.length), 0 < j → ¬txs[j].Coinbase)
    (all : ∃ k, V.room (r 14) m (k + total)) (n : Nat) (last : i + n = txs.length)
    (lt : i < txs.length)
    (first : made.length + 1 = i) (fits : StepsFit V K C after left coins (txs.drop i))
    (now : RoundState V lib cell r C K F m total txs.length i cost fees coins left made u heap)
    (u14 : u 14 = b) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 1810#64, u, heap⟩ fun t =>
      RunRefused V lib cell r C K F m total t ∧
          ¬(∃ spent, TxsPass C coins fees cost (txs.drop i) spent) ∨
        ∃ spent, TxsPass C coins fees cost (txs.drop i) spent ∧
          t.pc = coreRV64ConnectBlockBase + 2656#64 ∧
            RoundState V lib cell r C K F m total txs.length txs.length
              (cost + blockSigOpCost (coreSigOpCost C.flags) spent (txs.drop i))
              (fees + blockFees spent (txs.drop i)) (coins.applyTxsCore C.height (txs.drop i)) after
              (made ++ spent) t.regs t.mem := by
  induction n generalizing i u heap coins left fees cost made with
  | zero => omega
  | succ n ih =>
    rw [List.drop_eq_getElem_cons lt] at fits ⊢
    obtain ⟨check, fits⟩ := fits
    refine (runRound tools site lt (plain i lt (by omega)) first all check (fun spends found =>
      (fits spends found).imp fun _ h => h.1) now u14).bind ?_
    rintro ⟨pc, v, heap⟩ (⟨refused, wrong⟩ | ⟨spends, one, at_, v14, now⟩)
    · exact .done (.inl ⟨refused, fun ⟨spent, pass⟩ =>
        have ⟨coins, _, _, one, _⟩ := pass.head
        wrong ⟨coins, one⟩⟩)
    obtain ⟨left', fit, fits⟩ := fits spends one.found
    replace now := now _ fit
    by_cases more : i + 1 < txs.length
    · rw [ite_eq_left more] at at_
      obtain rfl := at_
      refine (ih (by omega) more (by rw [List.length_append]; exact congrArg (· + 1) first) fits
        now v14).mono ?_
      rintro ⟨pc, v, heap⟩ (⟨refused, wrong⟩ | ⟨spent, pass, rfl, now⟩)
      · refine .inl ⟨refused, fun ⟨spent, pass⟩ => ?_⟩
        obtain ⟨coins, others, rfl, two, pass⟩ := pass.head
        obtain rfl := Option.some.inj (two.found.symm.trans one.found)
        exact wrong ⟨others, pass⟩
      · refine .inr ⟨spends :: spent, .cons one pass, rfl, ?_⟩
        rw [blockSigOpCost, blockFees, List.zipWith_cons_cons, List.zipWith_cons_cons,
          List.sum_cons, List.sum_cons, ← Nat.add_assoc, ← Nat.add_assoc, List.append_cons]
        exact now
    · rw [ite_eq_right more] at at_
      obtain rfl := at_
      have done : i + 1 = txs.length := by omega
      rw [List.drop_of_length_le (Nat.le_of_eq done.symm)] at fits ⊢
      rw [done] at now
      refine .done (.inr ⟨[spends], .cons one (.nil now.under now.few), rfl, ?_⟩)
      have left : after ≤ left' := fits
      obtain ⟨few, under, a, used, F', o, len, now, enough, count⟩ := now
      rw [blockSigOpCost, blockFees, List.zipWith_cons_cons, List.zipWith_cons_cons,
        List.sum_cons, List.sum_cons]
      exact ⟨few, under, a, used, F', o, len, now, by omega, count⟩

/-- The loop over all transactions of a block. -/
theorem runLoop {tx : Tx} (tools : RunTools V K lib r C m)
    (site : RunSite p lib r C (tx :: txs) e rest b m) (mined : tx.Coinbase)
    (plain : ∀ tx ∈ txs, ¬tx.Coinbase)
    (none : ∀ o ∈ tx.body.spends, coins.lookup o = Option.none)
    (all : ∃ k, V.room (r 14) m (k + total))
    (room : totalRoom V [] tx + updateRoom V tx + next ≤ left)
    (fits : StepsFit V K C after next
      (coins.applyCore (tx.blockProvenance C.height) tx.body) txs)
    (now : RoundState V lib cell r C K F m total (txs.length + 1) 0 cost fees coins left [] u heap)
    (u14 : u 14 = b) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 1810#64, u, heap⟩ fun t =>
      RunRefused V lib cell r C K F m total t ∧
          ¬(∃ spent, TxsPass C coins fees cost (tx :: txs) spent) ∨
        ∃ spent, TxsPass C coins fees cost (tx :: txs) spent ∧
          t.pc = coreRV64ConnectBlockBase + 2656#64 ∧
            RoundState V lib cell r C K F m total (txs.length + 1) (txs.length + 1)
              (cost + blockSigOpCost (coreSigOpCost C.flags) spent (tx :: txs))
              (fees + blockFees spent (tx :: txs)) (coins.applyTxsCore C.height (tx :: txs)) after
              spent.tail t.regs t.mem := by
  refine (runFirst tools site (Nat.zero_lt_succ _) mined none all room now u14).bind ?_
  rintro ⟨pc, v, heap⟩ (⟨refused, wrong⟩ | ⟨one, at_, v14, now⟩)
  · exact .done (.inl ⟨refused, fun ⟨spent, pass⟩ =>
      have ⟨coins, _, _, one, _⟩ := pass.head
      wrong ⟨coins, one⟩⟩)
  by_cases more : 1 < (tx :: txs).length
  · rw [ite_eq_left more] at at_
    obtain rfl := at_
    refine (runRest tools site ?_ all txs.length (Nat.add_comm _ _) more rfl fits now v14).mono ?_
    · rintro (_ | j) lt some
      · omega
      · exact plain _ (List.getElem_mem _)
    rintro ⟨pc, v, heap⟩ (⟨refused, wrong⟩ | ⟨spent, pass, rfl, now⟩)
    · refine .inl ⟨refused, fun ⟨spent, pass⟩ => ?_⟩
      obtain ⟨coins, others, rfl, two, pass⟩ := pass.head
      obtain rfl := Option.some.inj (two.found.symm.trans one.found)
      exact wrong ⟨others, pass⟩
    · refine .inr ⟨[] :: spent, .cons one pass, rfl, ?_⟩
      rw [blockSigOpCost, blockFees, List.zipWith_cons_cons, List.zipWith_cons_cons,
        List.sum_cons, List.sum_cons, ← Nat.add_assoc, ← Nat.add_assoc]
      exact now
  · rw [ite_eq_right more] at at_
    obtain rfl := at_
    obtain rfl : txs = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at more; omega)
    refine .done (.inr ⟨[[]], .cons one (.nil now.under now.few), rfl, ?_⟩)
    have left : after ≤ next := fits
    obtain ⟨few, under, a, used, F', o, len, now, enough, count⟩ := now
    exact ⟨few, under, a, used, F', o, len, now, by omega, count⟩

end BtcLean.Impl.ISA.RV64.Chain
