import BtcLean.Consensus.ConnectContext
import BtcLean.Impl.ISA.RV64.Chain.CheckInputs.CheckSite
import BtcLean.Impl.ISA.RV64.Chain.Coins.UpdateCoins.Site
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunHeights
import BtcLean.Impl.ISA.RV64.Chain.Connect.ScriptCaches
import BtcLean.Impl.ISA.RV64.Chain.SigOpCost.TotalSite

/-!
# What the loop of `ConnectBlock` needs for one transaction

Checked claims: none, this module has definitions only.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus (ConnectContext)
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)}

/-- The room for a transaction that is not a coinbase and that spends the coins `spends`. -/
def roundRoom (V : CoinView p H) (K : ScriptCaches p H) (tx : Tx) (spends : List Coin) : Nat :=
  checkRoom V tx + heightRoom tx + tx.body.inputs.val.length * V.cost + totalRoom V spends tx +
    K.need tx spends + updateRoom V tx

/-- The facts about a transaction that is not a coinbase and that spends the coins `spends` of the
set `coins`. The loop has the room `left` for this transaction and for the later ones, and the
later ones get the room `rest`. -/
structure RoundFit (V : CoinView p H) (K : ScriptCaches p H) (C : ConnectContext) (coins : UtxoSet)
    (tx : Tx) (spends : List Coin) (left rest : Nat) : Prop where
  /-- The coins are not newer than the block. -/
  low : ∀ coin ∈ spends, coin.provenance.height ≤ C.height
  /-- The entries of the caches for scripts are right for the transaction. -/
  covers : K.covers tx spends
  /-- The outputs are new. -/
  fresh : ∀ j < tx.body.outputs.val.length, coins.lookup (madePoint tx j) = none
  /-- The room is enough. -/
  room : roundRoom V K tx spends + rest ≤ left

end BtcLean.Impl.ISA.RV64.Chain
