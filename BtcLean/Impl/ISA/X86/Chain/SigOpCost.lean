import BtcLean.Impl.ISA.X86.Chain.SigOpCost.CostRound

/-!
# Core's signature operation cost on x86-64

`GetTransactionSigOpCost` gives the number that Core adds up for the limit of a
block. The proof takes the contract of the coin lookup as a premise.

Checked claims:

* `costAll`: the loop returns the cost of the transaction.
* `leads_getTransactionSigOpCost`: the machine code returns the cost of the Lean
  function `Tx.sigOpCost`.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (costSoFar cost_all fixedCost totalRoom)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script (sigOpCost_of_coinbase)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H}
  {fs b : Word} {r : Nat → Word} {f : Flags} {flags : Script.Flags} {tx : Tx}
  {utxos : UtxoSet} {coins : List Coin} {F : List (Word × Nat)} {i : Nat} {m : Memory}

/-- The loop returns the cost of the transaction. -/
theorem costAll (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (access : AccessesCoins V lib fs m) (total : TotalSite V r flags tx utxos coins F m)
    (plain : ¬tx.Coinbase) (start : readLE m (r 7) 8 = b) {t : State} {k : Nat}
    (rest : i + k = tx.body.inputs.val.length) (lt : i < tx.body.inputs.val.length)
    (now : CostLoop V fs r b flags tx utxos coins F m i t) :
    Leads p lib t
      (TotalBack V r f fs utxos F (totalRoom V coins tx) (tx.sigOpCost flags coins) m) := by
  induction k generalizing i t with
  | zero => omega
  | succ k ih =>
    refine (costRound (f := f) host cover access total plain lt start now).bind ?_
    rintro t (done | ⟨more, now⟩)
    · exact .done done
    · exact ih (by omega) more now

set_option maxRecDepth 65536 in
/-- `GetTransactionSigOpCost` returns the cost of the Lean rule. -/
theorem leads_getTransactionSigOpCost (host : Host p lib fs)
    (code : Linked p CoreConnectAMD64.image m) (callees : Linked p CoreBlockAMD64.image m)
    (cover : lib.Covers (heapLibrary (native H))) (access : AccessesCoins V lib fs m)
    (total : TotalSite V r flags tx utxos coins F m) :
    Leads p lib ⟨coreAMD64GetTransactionSigOpCostBase, r, f, m, fs⟩
      (TotalBack V r f fs utxos F (totalRoom V coins tx) (tx.sigOpCost flags coins) m) := by
  refine (totalStart (cost := totalRoom V coins tx) host code callees total).bind ?_
  rintro t (⟨done, yes⟩ | ⟨now, plain⟩)
  · rw [sigOpCost_of_coinbase flags coins yes]
    exact .done done
  refine (totalHash host cover access total rfl now).bind ?_
  rintro ⟨_, u, g, heap, seg⟩ ⟨at_, tls, regs, u2, u6, slot, F', now⟩
  dsimp only at at_ tls regs u2 u6 slot now
  subst at_
  obtain rfl := tls.symm
  have site := total.site
  have small := site.count
  have ⟨u4, u12, u13, u14, df⟩ := regs
  have code' := now.saved.code .getTransactionSigOpCost
  x_run code' 112 203
  have none : costSoFar flags coins tx 0 = fixedCost flags coins tx := Nat.add_zero _
  refine leads_branch (fun yes => ?_) fun no => ?_
  · have empty : tx.body.inputs.val.length = 0 := by
      have := (BitVec.add_right_inj _).mp (yes.trans (BitVec.add_zero _).symm)
      have := congrArg BitVec.toNat this
      rw [toNat_small (by omega), toNat_small (by omega)] at this
      omega
    refine totalEnd host site now (Nat.le_add_right _ _) (by x_fact) (by x_fact) ?_
    rw [← cost_all plain, empty, none]
    exact u12
  · x_run code' 112
    refine costAll host cover access total plain rfl (i := 0) (Nat.zero_add _)
      (Nat.pos_of_ne_zero fun empty => no (by rw [empty]; exact BitVec.add_zero _))
      ⟨rfl, rfl, ⟨?_, by x_fact, by x_fact⟩, by x_fact, by x_fact, slot, F', now⟩
    rw [none]
    constructor <;> x_fact

end BtcLean.Impl.ISA.X86.Chain
