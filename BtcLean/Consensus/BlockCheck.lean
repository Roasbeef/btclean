import BtcLean.Consensus.BlockStateless
import BtcLean.Consensus.BlockMerkle
import BtcLean.Consensus.BlockWitness
/-!
  # The composed block rule without chain state

  The checks of `CheckBlock` (Bitcoin Core v28.0,
  `src/validation.cpp:3999-4062`) other than the header check, and the
  witness and weight checks of `ContextualCheckBlock` (`:4260-4272`), as one
  rule over (height of the new block, block). Only the witness rule reads
  the height; every other rule reads the block alone, through
  `Rule.contramap Prod.snd`.

  The bundle is in Core's order: the merkle rule (`CheckMerkleRoot`,
  `:4017`), the `CheckBlock` bundle of `BlockStateless.lean` (`:4028-4056`),
  the witness rule (`:4260`), and the weight rule (`:4270`). Left out, and
  required separately for full acceptance: the header checks (proof of work
  and the contextual header rules), the other checks of
  `ContextualCheckBlock` (`bad-txns-nonfinal`, `bad-cb-height`), and
  everything in `ConnectBlock`.

  Checked claims:

  * `blockStatelessRule_check_iff`: the composed rule accepts (height,
    block) exactly when the block passes Core's merkle check, the five
    `CheckBlock` rules, the witness rule at that height, and the weight rule.
  * `Block.statelessChecks_iff`: the same condition, with the coinbase and
    transaction checks restated as a `CoinbaseWellFormed` coinbase followed
    by `WellFormed` transactions.
  * `Block.merkleCommits_of_blockStatelessRule`: an accepted block satisfies
    `merkleCommits`.
-/

namespace BtcLean

open Consensus

/-- The block passes every check of the composed rule at `height`, with SegWit
active from `segwitHeight`: Core's merkle check, `bad-blk-length`,
`bad-cb-missing`, `bad-cb-multiple`, `CheckTransaction` on every transaction,
`bad-blk-sigops`, the witness rule, and `bad-blk-weight`. -/
def Block.StatelessChecks (segwitHeight height : Nat) (b : Block) : Prop :=
  b.MerkleChecked
    ∧ b.LengthWithinLimits ∧ b.FirstIsCoinbase ∧ b.NoLaterCoinbase
    ∧ b.AllCheckTransaction
    ∧ LegacySigOpCountWithinLimit Tx.legacySigOpCount b.txs.val
    ∧ b.WitnessMalleationChecked segwitHeight height
    ∧ b.WeightWithinLimit

namespace Consensus

/-- The composed rule over (height of the new block, block), with SegWit
active from `segwitHeight`: the merkle rule, the `CheckBlock` bundle, the
witness rule and the weight rule, in Core's order. -/
def blockStatelessRule (segwitHeight : Nat) : Rule (Nat × Block) :=
  Rule.all
    [Rule.contramap Prod.snd merkleRule,
      Rule.contramap Prod.snd checkBlockRule,
      witnessRule segwitHeight,
      Rule.contramap Prod.snd blockWeightRule]

/-- The composed rule accepts (height, block) exactly when the block passes
Core's merkle check, the five `CheckBlock` rules, the witness rule at that
height, and the weight rule. -/
theorem blockStatelessRule_check_iff (segwitHeight height : Nat) (b : Block) :
    (blockStatelessRule segwitHeight).check (height, b) = true ↔
      b.StatelessChecks segwitHeight height := by
  rw [(blockStatelessRule segwitHeight).check_iff]
  simp only [blockStatelessRule, Rule.all, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq]
  change b.MerkleChecked ∧ checkBlockRule.Holds b ∧ _ ∧ b.WeightWithinLimit ↔ _
  rw [← checkBlockRule.check_iff, checkBlockRule_check_iff]
  unfold Block.StatelessChecks
  exact Iff.intro (fun ⟨hm, ⟨h1, h2, h3, h4, h5⟩, hw, hweight⟩ =>
      ⟨hm, h1, h2, h3, h4, h5, hw, hweight⟩)
    (fun ⟨hm, h1, h2, h3, h4, h5, hw, hweight⟩ =>
      ⟨hm, ⟨h1, h2, h3, h4, h5⟩, hw, hweight⟩)

end Consensus

/-- The composed condition holds exactly when the block passes Core's merkle
check and `bad-blk-length`, its transactions are a `CoinbaseWellFormed`
coinbase followed by `WellFormed` transactions, and it passes the legacy
signature-operation limit, the witness rule and the weight rule. -/
theorem Block.statelessChecks_iff (segwitHeight height : Nat) (b : Block) :
    b.StatelessChecks segwitHeight height ↔
      b.MerkleChecked ∧ b.LengthWithinLimits
        ∧ (∃ coinbase rest, b.txs.val = coinbase :: rest
            ∧ coinbase.CoinbaseWellFormed ∧ ∀ tx ∈ rest, tx.WellFormed)
        ∧ LegacySigOpCountWithinLimit Tx.legacySigOpCount b.txs.val
        ∧ b.WitnessMalleationChecked segwitHeight height
        ∧ b.WeightWithinLimit := by
  rw [← Block.coinbaseTransactions_iff]
  unfold Block.StatelessChecks
  exact Iff.intro (fun ⟨hm, hl, h1, h2, h3, h4, h5, h6⟩ => ⟨hm, hl, ⟨h1, h2, h3⟩, h4, h5, h6⟩)
    (fun ⟨hm, hl, ⟨h1, h2, h3⟩, h4, h5, h6⟩ => ⟨hm, hl, h1, h2, h3, h4, h5, h6⟩)

/-- A block the composed rule accepts satisfies `merkleCommits`: its txid list
is canonical and its merkle root is the header's. -/
theorem Block.merkleCommits_of_blockStatelessRule {segwitHeight height : Nat} {b : Block}
    (h : (blockStatelessRule segwitHeight).check (height, b) = true) : b.merkleCommits :=
  Block.merkleCommits_of_merkleChecked ((blockStatelessRule_check_iff _ _ _).mp h).1

end BtcLean
