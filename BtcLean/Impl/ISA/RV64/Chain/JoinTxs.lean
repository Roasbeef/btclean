import BtcLean.Consensus.BlockReward
import BtcLean.Impl.ISA.RV64.Chain.BtcdConnectEach

/-!
  # What btcd's checkConnectBlock knows about the transactions of a block

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- What the function knows about the transactions of a block that has passed the first checks. -/
structure JoinTxs (txs : List Tx) : Prop where
  /-- The sizes. -/
  small : ∀ tx ∈ txs, Bounded tx
  /-- There are not many inputs. -/
  few : ∀ tx ∈ txs, tx.body.inputs.val.length < 2 ^ 24
  /-- Each transaction has an input. -/
  pos : ∀ tx ∈ txs, 0 < tx.body.inputs.val.length
  /-- The amounts are in range. -/
  sums : ∀ tx ∈ txs, tx.valueOut ≤ Consensus.maxMoney
  /-- Only the first transaction is a coinbase. -/
  first : ∀ (i : Nat) (lt : i < txs.length), txs[i].Coinbase ↔ i = 0
  /-- There are not many transactions. -/
  length : txs.length < 2 ^ 24

end BtcLean.Impl.ISA.RV64.Chain
