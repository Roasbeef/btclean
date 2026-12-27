import BtcLean.Impl.ISA.RV64.Chain.SigOpCost.CostRound

/-!
# Core's signature operation cost on RV64

`GetTransactionSigOpCost` gives the number that Core adds up for the limit of a
block. The proof takes the contract of the coin lookup as a premise.

Checked claims:

* `costAll`: the loop returns the cost of the transaction.
* `leads_getTransactionSigOpCost`: the machine code returns the cost of the Lean
  function `Tx.sigOpCost`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Count (sx)
open CoreSpend (Data heapLibrary)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u : Nat → Word} {cell b : Word} {tx : Tx} {utxos : UtxoSet} {coins : List Coin}
  {F F' : List (Word × Nat)} {i n spent cost : Nat} {m heap : Memory} {flags : Flags}

/-- The loop returns the cost of the transaction. -/
theorem costAll (cover : lib.Covers (heapLibrary H)) (access : AccessesCoins V lib m)
    (total : TotalSite V lib r flags tx utxos coins F m) (plain : ¬tx.Coinbase)
    (start : readLE m (r 10) 8 = b) {t : State} {k : Nat}
    (rest : i + k = tx.body.inputs.val.length) (lt : i < tx.body.inputs.val.length)
    (now : CostLoop V lib cell r b flags tx utxos coins F m i t) :
    Leads p lib t (TotalBack V r utxos F (totalRoom V coins tx) (tx.sigOpCost flags coins) m) := by
  induction k generalizing i t with
  | zero => omega
  | succ k ih =>
    refine (costRound cover access total plain lt start now).bind ?_
    rintro t (done | ⟨more, now⟩)
    · exact .done done
    · exact ih (by omega) more now

set_option maxRecDepth 65536 in
/-- `GetTransactionSigOpCost` returns the cost of the Lean rule. -/
theorem leads_getTransactionSigOpCost (host : Host p lib cell m)
    (code : Linked p CoreConnectRV64.image m) (callees : Linked p CoreBlockRV64.image m)
    (cover : lib.Covers (heapLibrary H)) (access : AccessesCoins V lib m)
    (total : TotalSite V lib r flags tx utxos coins F m) :
    Leads p lib ⟨coreRV64GetTransactionSigOpCostBase, r, m⟩
      (TotalBack V r utxos F (totalRoom V coins tx) (tx.sigOpCost flags coins) m) := by
  refine (totalStart (cost := totalRoom V coins tx) host code callees total).bind ?_
  rintro t (⟨done, yes⟩ | ⟨now, plain⟩)
  · rw [sigOpCost_of_coinbase flags coins yes]
    exact .done done
  refine (totalHash cover access total rfl now).bind ?_
  rintro ⟨pc, u, heap⟩ ⟨at_, regs, u11, u12, F', now⟩
  dsimp only at at_ regs u11 u12 now
  subst at_
  have site := total.site
  have count := site.count
  obtain ⟨⟨perInput, perInputFixed, inverse⟩, -, -⟩ := (site.inverses.frozen now.same).words
  obtain ⟨u2, u8, u9, u18, u22, u25, kept⟩ := id regs
  have code' := now.saved.code .getTransactionSigOpCost
  rv_run code' 102 184
  have none : costSoFar flags coins tx 0 = fixedCost flags coins tx := Nat.add_zero _
  by_cases empty : tx.body.inputs.val.length = 0
  · rw [ite_eq_left (by rw [empty, Nat.mul_zero]; exact BitVec.add_zero _)]
    refine totalEnd site.link site.stack now (Nat.le_add_right _ _) ?_
    rw [← cost_all plain, empty, none]
    exact regs
  · rw [ite_eq_right fun eq => empty (by
      have := (BitVec.add_right_inj _).mp (eq.trans (BitVec.add_zero _).symm)
      have := congrArg BitVec.toNat this
      rw [toNat_small (by omega), toNat_small (by omega)] at this
      omega)]
    rv_run code' 102
    refine costAll cover access total plain rfl (i := 0) (Nat.zero_add _) (by omega)
      ⟨rfl, ⟨?_, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩, by rv_fact, by rv_fact, F', now⟩
    rw [none]
    constructor
    case kept => dsimp only; rv_keeps
    all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain
