import BtcLean.Consensus.BlockFreshOutpoints
import BtcLean.Impl.ISA.BlockRules.BodyCheck

/-!
  # The rules about the structure of a block

  A node can check these rules when it knows the headers before a block. They
  do not depend on any coin.

  Checked claims:
  * `BlockStructure.of_connects`: a block that connects has the structure.
  * `connects_nodup`: a block that connects has distinct transaction ids. For
    this, the block must not create an outpoint that is unspent already, and
    its transactions must not show a collision of SHA-256.
-/

namespace BtcLean.Impl.ISA.BlockRules

open BtcLean.Consensus BtcLean.Consensus.Pow

/-- These are the fields of `BlockConnects` that read no coin, without the rule
for a signet. -/
structure BlockStructure (pow : PowParams) (params : ChainParams) (s : ChainState)
    (b : BtcLean.Block) : Prop where
  /-- The header meets the rules on top of the headers of the chain. -/
  header : (headerParams pow params).headerRule.Holds (s.headers, b.header)
  /-- The body meets the rules that need no chain, and the witness rules. -/
  stateless : (blockStatelessRule params.scriptFlags.segwitHeight).Holds (s.height, b)
  /-- The coinbase starts with the height. -/
  coinbaseHeight : (coinbaseHeightRule params).Holds (s.height, b)
  /-- Every transaction is final. -/
  finality : (blockFinalityRule params).Holds (s.height, s.headers, b)

variable {pow : PowParams} {params : ChainParams} {s : ChainState} {b : BtcLean.Block}

/-- A block that connects has the structure. -/
theorem BlockStructure.of_connects (h : BlockConnects pow params s b) :
    BlockStructure pow params s b := ⟨h.header, h.stateless, h.coinbaseHeight, h.finality⟩

/-- A block that connects has distinct transaction ids. -/
theorem connects_nodup (h : BlockConnects pow params s b)
    (new : CreatesNoUnspent s.utxos b.txs.val) (hard : NoTxidCollision b.txs.val) :
    (b.txs.val.map Tx.txid).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map, List.pairwise_iff_getElem]
  exact fun i j _ lt less => h.txid_ne_of_createsNoUnspent new hard j lt i less

end BtcLean.Impl.ISA.BlockRules
