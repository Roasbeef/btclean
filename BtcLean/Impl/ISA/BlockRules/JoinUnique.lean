import BtcLean.Impl.ISA.BlockRules.BlockJoin
import BtcLean.Impl.ISA.BlockRules.CoinScripts
import BtcLean.Impl.ISA.BlockRules.JoinRules

/-!
  # The answer of btcd's checkConnectBlock

  The loops of the function have one result only, so a block that fails one check is not accepted
  with another view or another sum of fees.

  Checked claims:
  * `CoinTable.joins_unique`: the view and the fees behind the first loop.
  * `CoinTable.not_joins`: a block fails if one of its checks fails.
-/

namespace BtcLean.Impl.ISA.BlockRules

open Consensus BtcLean.Script

variable {t t' t'' : CoinTable} {height sum fees fees' fees'' halving : Nat} {txs : List Tx}
  {flags : Flags} {locks : Prop} {scripts : CoinTable → Prop} {l : List BlockHeader}

/-- The loop over the transactions has one result. -/
theorem CoinTable.joins_unique (h : Joins flags height t txs sum fees t' fees')
    (h' : Joins flags height t txs sum fees t'' fees'') : t'' = t' ∧ fees'' = fees' := by
  induction txs generalizing t sum fees with
  | nil => exact ⟨h'.1.trans h.1.symm, h'.2.trans h.2.symm⟩
  | cons tx txs ih =>
    obtain ⟨c, cost, _, _, _, x, at_, rest⟩ := h
    obtain ⟨c', cost', _, _, _, x', at_', rest'⟩ := h'
    cases at_.symm.trans at_'
    cases cost.symm.trans cost'
    exact ih rest rest'

/-- The block fails if a check behind the first loop fails. -/
theorem CoinTable.not_joins (h : Joins flags l.length t txs 0 0 t' fees')
    (no : ¬((fees' + blockSubsidy halving l.length < 2 ^ 63 ∧
      (txs.head?.map Tx.valueOut).getD 0 ≤ fees' + blockSubsidy halving l.length) ∧
      (locks → ∀ tx ∈ txs, LockMet l.length (medianTimePast l) (t'.lockOf True l tx)) ∧
      scripts t')) : ¬∃ t', t.JoinsBlock halving flags locks scripts l txs t' := by
  rintro ⟨t'', yes⟩
  obtain ⟨fees'', joins, sums⟩ := yes.joins
  obtain ⟨rfl, rfl⟩ := joins_unique h joins
  exact no ⟨sums, yes.met, yes.scripts⟩

/-- The rules that btcd applies to the scripts of the block with the header `h` behind the headers
`l`. The deployments are those of the relative lock times, of the witnesses and of Taproot. -/
def blockFlags (P : ChainParams) (hashes : Prop) (active : BitVec 64 → List BlockHeader → Prop)
    (h : BlockHeader) (l : List BlockHeader) [Decidable hashes] [Decidable (active 2#64 l)]
    [Decidable (active 3#64 l)] [Decidable (active 4#64 l)] : Flags :=
  joinFlags hashes (RuleCounts 3 P.scriptFlags.derSigHeight h l.length)
    (RuleCounts 4 P.scriptFlags.checkLockTimeVerifyHeight h l.length) (active 2#64 l)
    (active 3#64 l) (active 4#64 l)

end BtcLean.Impl.ISA.BlockRules
