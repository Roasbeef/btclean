import BtcLean.Consensus.CoinbaseStateless
/-!
  # Core's `CheckTransaction`, for every transaction

  `Tx.WellFormed` (`TxStateless.lean`) states `CheckTransaction` for a
  non-coinbase transaction and `Tx.CoinbaseWellFormed`
  (`CoinbaseStateless.lean`) states it for a coinbase. Core runs one
  function on every transaction of a block (Bitcoin Core v28.0,
  `src/validation.cpp:4040-4049`), branching on `IsCoinBase` only for the
  last check (`src/consensus/tx_check.cpp:11-60`):

  ```cpp
  if (tx.vin.empty()) return ... "bad-txns-vin-empty";              // :14-15
  if (tx.vout.empty()) return ... "bad-txns-vout-empty";            // :16-17
  if (GetSerializeSize(TX_NO_WITNESS(tx)) * WITNESS_SCALE_FACTOR
      > MAX_BLOCK_WEIGHT) return ... "bad-txns-oversize";           // :19-21
  // per-output and running MoneyRange checks                       // :24-34
  // duplicate prevouts: "bad-txns-inputs-duplicate"                // :41-45
  if (tx.IsCoinBase()) {
      if (tx.vin[0].scriptSig.size() < 2
          || tx.vin[0].scriptSig.size() > 100) return ... "bad-cb-length";
  } else {
      for (txin : tx.vin) if (txin.prevout.IsNull())
          return ... "bad-txns-prevout-null";                       // :47-57
  }
  ```

  `Tx.CheckTransaction` is that function, clause for clause, reusing the
  named predicates of `TxStateless.lean`. The money clauses are
  `Tx.TotalOutputValueLeMaxMoney`, for the reason that module's header
  gives: amounts are `UInt64` and sums are `Nat`, so the single bound on the
  sum is equivalent to Core's per-output and running checks (a value Core
  would read as negative is above `maxMoney` here). The oversize clause is
  written in Core's weight-unit form.

  Checked claims:

  * `Tx.WellFormed.not_coinbase`: a transaction satisfying the non-coinbase
    premises is not a coinbase.
  * `Tx.checkTransaction_iff`: `CheckTransaction` holds exactly when the
    transaction is a coinbase satisfying `CoinbaseWellFormed`, or is not a
    coinbase and satisfies `WellFormed`.
-/

namespace BtcLean

/-- The coinbase scriptSig length check of `CheckTransaction`: the first
input's scriptSig has between 2 and 100 bytes, inclusive (`bad-cb-length`,
`tx_check.cpp:49-50`). Vacuous on a transaction without inputs, which the
earlier `bad-txns-vin-empty` clause rejects. -/
def Tx.FirstScriptSigSizeWithinCoinbaseBounds (tx : Tx) : Prop :=
  match tx.body.inputs.val with
  | input :: _ =>
    Consensus.minCoinbaseScriptSigSize ≤ input.scriptSig.code.val.length
      ∧ input.scriptSig.code.val.length ≤ Consensus.maxCoinbaseScriptSigSize
  | [] => True

/-- Decide the coinbase scriptSig length check. -/
instance instDecidableFirstScriptSigSizeWithinCoinbaseBounds :
    DecidablePred Tx.FirstScriptSigSizeWithinCoinbaseBounds :=
  fun tx => by
    unfold Tx.FirstScriptSigSizeWithinCoinbaseBounds
    split <;> infer_instance

/-- Core's `CheckTransaction` (`tx_check.cpp:11-60`): some input, some output,
a stripped size whose weight-unit measure is at most `MAX_BLOCK_WEIGHT`,
output values within `maxMoney`, no repeated prevout, and then, for a
coinbase, a first scriptSig of 2 to 100 bytes, and otherwise no null
prevout. -/
def Tx.CheckTransaction (tx : Tx) : Prop :=
  tx.InputsNonempty
    ∧ tx.OutputsNonempty
    ∧ tx.strippedSize * Consensus.witnessScaleFactor ≤ Consensus.maxBlockWeight
    ∧ tx.TotalOutputValueLeMaxMoney
    ∧ tx.AllInputOutpointsDistinct
    ∧ (if tx.Coinbase then tx.FirstScriptSigSizeWithinCoinbaseBounds
        else tx.AllInputOutpointsNeNull)

/-- Decide `CheckTransaction` clause by clause. -/
instance instDecidableCheckTransaction : DecidablePred Tx.CheckTransaction :=
  fun _ => by unfold Tx.CheckTransaction; infer_instance

/-- A transaction satisfying the non-coinbase premises is not a coinbase: its
inputs are nonempty and none claims the null outpoint. -/
theorem Tx.WellFormed.not_coinbase {tx : Tx} (h : tx.WellFormed) : ¬ tx.Coinbase := by
  intro hcb
  unfold Tx.Coinbase at hcb
  split at hcb
  · rename_i input hinputs
    exact h.allInputOutpointsNeNull input.prevout
      (by simp [TxBody.spends, hinputs]) hcb
  · exact hcb

/-- `CheckTransaction` holds exactly when the transaction is a coinbase
satisfying the coinbase premises, or is not a coinbase and satisfies the
non-coinbase premises. -/
theorem Tx.checkTransaction_iff (tx : Tx) :
    tx.CheckTransaction ↔
      if tx.Coinbase then tx.CoinbaseWellFormed else tx.WellFormed := by
  unfold Tx.CheckTransaction
  rw [← Tx.strippedSize_bound_iff_core]
  by_cases hcb : tx.Coinbase
  · simp only [hcb, ite_true]
    have hshape := hcb
    unfold Tx.Coinbase at hshape
    split at hshape
    · rename_i input hinputs
      constructor
      · rintro ⟨-, houts, hsize, hvalue, -, hlen⟩
        simp only [Tx.FirstScriptSigSizeWithinCoinbaseBounds, hinputs] at hlen
        refine ⟨hcb, houts, hvalue, hsize, ?_, ?_⟩
        · intro i hi
          simp only [hinputs, List.mem_singleton] at hi
          subst hi
          exact hlen.1
        · intro i hi
          simp only [hinputs, List.mem_singleton] at hi
          subst hi
          exact hlen.2
      · rintro ⟨-, houts, hvalue, hsize, hmin, hmax⟩
        refine ⟨by simp [Tx.InputsNonempty, hinputs], houts, hsize, hvalue,
          by simp [Tx.AllInputOutpointsDistinct, TxBody.spends, hinputs], ?_⟩
        simp only [Tx.FirstScriptSigSizeWithinCoinbaseBounds, hinputs]
        exact ⟨hmin input (by simp [hinputs]), hmax input (by simp [hinputs])⟩
    · exact hshape.elim
  · simp only [hcb, ite_false]
    constructor
    · rintro ⟨hins, houts, hsize, hvalue, hdistinct, hnull⟩
      exact ⟨hins, houts, hdistinct, hnull, hvalue, hsize⟩
    · rintro ⟨hins, houts, hdistinct, hnull, hvalue, hsize⟩
      exact ⟨hins, houts, hsize, hvalue, hdistinct, hnull⟩

end BtcLean
