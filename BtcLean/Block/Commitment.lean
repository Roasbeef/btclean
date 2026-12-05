import BtcLean.Block.Block
import BtcLean.Transaction.Txid
import BtcLean.Crypto.Merkle
/-!
  # The block's merkle commitment

  The validity condition tying a block's header to its body: the transaction
  ids form a canonical list whose merkle root is the header's `merkleRoot`.
  Root equality alone is not enough — the padding ambiguity (CVE-2012-2459)
  lets a non-canonical list share a canonical list's root — so this
  condition adds canonicality of the list itself. Core's actual rule is
  stronger: `Block.MerkleChecked` (`Consensus/BlockMerkle.lean`) asks for a
  clear mutation flag, which implies canonicality, and also rejects a
  canonical block of two equal transactions. `merkleCommits` is a
  consequence of it (`Block.merkleCommits_of_merkleChecked`).

  The SegWit witness commitment — the wtxid merkle root committed in the
  coinbase — is `WitnessCommitment.lean`, the sibling leaf built on the
  same pattern.

  Checked claims:

  * `Block.merkleCommits` is decidable, so real blocks are checked against it
    in the golden vectors and the `lake test` fixture.
-/

namespace BtcLean

/-- The merkle commitment a consensus-valid block satisfies: its transaction
ids form a canonical list whose merkle root is the header's. With
`Merkle.root_binding_of_canonical`, two such blocks sharing a header agree on
their txid lists — or exhibit a concrete double-SHA-256 collision. -/
def Block.merkleCommits (b : Block) : Prop :=
  Merkle.Canonical (b.txs.val.map Tx.txid)
    ∧ Merkle.root (b.txs.val.map Tx.txid) = b.header.merkleRoot

/-- Decide whether a block's transaction ids satisfy its merkle commitment. -/
instance instDecidableMerkleCommits : DecidablePred Block.merkleCommits := fun _ =>
  inferInstanceAs (Decidable (_ ∧ _))

end BtcLean
