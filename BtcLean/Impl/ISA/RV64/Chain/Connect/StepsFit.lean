import BtcLean.Impl.ISA.RV64.Chain.Connect.RoundFit

/-!
# What the loop of `ConnectBlock` needs for the transactions after the coinbase

Checked claims: none, this module has a definition only.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (ConnectContext)
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)}

/-- Each transaction has the facts of `RoundFit` for the coins that it finds after the transactions
before it. The loop has the room `left` and leaves the room `after`. -/
def StepsFit (V : CoinView p H) (K : ScriptCaches p H) (C : ConnectContext) (after : Nat) :
    Nat → UtxoSet → List Tx → Prop
  | left, _, [] => after ≤ left
  | left, coins, tx :: txs => checkRoom V tx ≤ left ∧
      ∀ spends, tx.inputCoins? coins = some spends →
        ∃ rest, RoundFit V K C coins tx spends left rest ∧
          StepsFit V K C after rest (coins.applyCore (tx.blockProvenance C.height) tx.body) txs

end BtcLean.Impl.ISA.RV64.Chain
