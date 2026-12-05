import BtcLean.Block.Commitment
import BtcLean.Impl.BitcoinCore.Merkle
import BtcLean.Consensus.Rule
/-!
  # The merkle rule as Bitcoin Core checks it

  `CheckMerkleRoot` (Bitcoin Core v28.0, `src/validation.cpp:3918-3943`)
  computes `BlockMerkleRoot(block, &mutated)` (`src/consensus/merkle.cpp:65-73`,
  which calls `ComputeMerkleRoot` at `:45-63` on the txids) and rejects the
  block with `bad-txnmrklroot` when the root differs from the header's, and
  with `bad-txns-duplicate` when the mutated flag is set. The flag is set
  when, at any level of the tree, some even-aligned adjacent pair of nodes is
  equal (`merkle.cpp:48-51`).

  `Block.MerkleChecked` states that check over the existing transcription
  `Impl.BitcoinCore.computeMerkleRoot`. It is stronger than
  `Block.merkleCommits` (`Block/Commitment.lean`), which asks for
  `Merkle.Canonical` instead of a clear flag: a clear flag implies
  canonicality (`Impl.BitcoinCore.canonical_of_not_mutated`), but a block of
  two equal transactions is canonical and still sets the flag
  (`Block.merkleCommits_and_not_merkleChecked_of_pair`). The consensus
  condition is `MerkleChecked`; `merkleCommits` is a consequence of it.

  Checked claims:

  * `Block.merkleChecked_iff`: Core's check holds exactly when the spec root
    `Merkle.root` of the txids is the header's root and the mutated flag is
    clear.
  * `Block.merkleCommits_of_merkleChecked`: a block passing Core's check
    satisfies `merkleCommits`.
  * `Block.merkleCommits_and_not_merkleChecked_of_pair`: a block whose
    transactions are one transaction twice, with the header root over the
    two txids, satisfies `merkleCommits` and fails Core's check.
  * `Block.not_forall_merkleCommits_imp_merkleChecked`: `merkleCommits`
    does not imply Core's check.
  * `merkleRule_check_iff`: the rule accepts exactly the blocks passing
    Core's check.
-/

namespace BtcLean

open Impl.BitcoinCore

/-- Core's `CheckMerkleRoot` (`validation.cpp:3918-3943`): the root
`ComputeMerkleRoot` returns over the txids equals the header's merkle root
(`bad-txnmrklroot`), and its mutated flag is clear (`bad-txns-duplicate`). -/
def Block.MerkleChecked (b : Block) : Prop :=
  (computeMerkleRoot (b.txs.val.map Tx.txid)).1 = b.header.merkleRoot
    ∧ (computeMerkleRoot (b.txs.val.map Tx.txid)).2 = false

/-- Decide Core's merkle check by running the transcription. -/
instance instDecidableMerkleChecked : DecidablePred Block.MerkleChecked :=
  fun _ => by unfold Block.MerkleChecked; infer_instance

/-- Core's merkle check holds exactly when the spec merkle root of the txids
is the header's merkle root and Core's mutated flag is clear. -/
theorem Block.merkleChecked_iff (b : Block) :
    b.MerkleChecked ↔
      Merkle.root (b.txs.val.map Tx.txid) = b.header.merkleRoot
        ∧ (computeMerkleRoot (b.txs.val.map Tx.txid)).2 = false := by
  rw [Block.MerkleChecked, computeMerkleRoot_fst, computeRoot_eq_root]

/-- A block passing Core's merkle check satisfies `merkleCommits`: its txid
list is canonical and its merkle root is the header's. -/
theorem Block.merkleCommits_of_merkleChecked {b : Block} (h : b.MerkleChecked) :
    b.merkleCommits := by
  rw [Block.merkleChecked_iff] at h
  exact ⟨canonical_of_not_mutated _ h.2, h.1⟩

/-- A block whose transaction list is one transaction twice, and whose header
merkle root is the merkle root of the two txids, satisfies `merkleCommits` but
fails Core's merkle check: the pair is canonical, and Core's scan finds the
equal pair. -/
theorem Block.merkleCommits_and_not_merkleChecked_of_pair {b : Block} {tx : Tx}
    (htxs : b.txs.val = [tx, tx])
    (hroot : b.header.merkleRoot = Merkle.root [tx.txid, tx.txid]) :
    b.merkleCommits ∧ ¬ b.MerkleChecked := by
  have hids : b.txs.val.map Tx.txid = [tx.txid, tx.txid] := by simp [htxs]
  refine ⟨⟨?_, by rw [hids, hroot]⟩, ?_⟩
  · rw [hids]
    rfl
  · rintro ⟨-, hm⟩
    rw [hids, computeMerkleRoot] at hm
    simp [levelMutation] at hm

/-- `merkleCommits` does not imply Core's merkle check: some block satisfies
the first and fails the second. The witness is the block of two copies of the
empty transaction `Tx.empty 2 0`, with the header's merkle root set to the
root of the two txids. -/
theorem Block.not_forall_merkleCommits_imp_merkleChecked :
    ¬ ∀ b : Block, b.merkleCommits → b.MerkleChecked := by
  intro h
  let tx : Tx := .empty 2 0
  let b : Block :=
    { header :=
        { version := 0, prevBlockHash := 0, merkleRoot := Merkle.root [tx.txid, tx.txid],
          time := 0, bits := 0, nonce := 0 }
      txs := ⟨[tx, tx], by decide⟩ }
  have hpair := Block.merkleCommits_and_not_merkleChecked_of_pair (b := b) (tx := tx) rfl rfl
  exact hpair.2 (h b hpair.1)

namespace Consensus

/-- The merkle rule of `CheckBlock`: `bad-txnmrklroot` and
`bad-txns-duplicate`. -/
def merkleRule : Rule Block := Rule.ofDecidable Block.MerkleChecked

/-- The merkle rule accepts a block exactly when the merkle root of its txids
is the header's root and Core's mutated flag is clear. -/
theorem merkleRule_check_iff (b : Block) :
    merkleRule.check b = true ↔
      Merkle.root (b.txs.val.map Tx.txid) = b.header.merkleRoot
        ∧ (computeMerkleRoot (b.txs.val.map Tx.txid)).2 = false := by
  rw [merkleRule.check_iff]
  exact Block.merkleChecked_iff b

end Consensus

end BtcLean
