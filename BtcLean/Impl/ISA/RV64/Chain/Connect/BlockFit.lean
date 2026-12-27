import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyFlags
import BtcLean.Impl.ISA.RV64.Chain.Connect.StepsFit

/-!
# The conditions of `ConnectBlock` for the state in front of the block

`ConnectBlock` relies on facts about its coins that hold in a valid chain. It does not test them.

Checked claims: none, this module has definitions only.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (ChainState)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)}

/-- The facts about the transactions that the proof takes from the state in front of the block. The
loop has the room `left`. -/
structure BlockFit (V : CoinView p H) (K : ScriptCaches p H) (s : ChainState) (b : BtcLean.Block)
    (left after : Nat) : Prop where
  /-- The set has no coin with the outpoint of a coinbase input. -/
  null : s.utxos.lookup OutPoint.null = none
  /-- The room for the coinbase and the conditions for the other transactions. -/
  steps : ∀ tx txs, b.txs.val = tx :: txs → ∃ next,
    totalRoom V [] tx + updateRoom V tx + next ≤ left ∧
      StepsFit V K (mainContext s b) after next
        (s.utxos.applyCore (tx.blockProvenance s.height) tx.body) txs

end BtcLean.Impl.ISA.RV64.Chain
