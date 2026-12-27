import BtcLean.Consensus.BlockWitness
import BtcLean.Impl.ISA.BlockRules.Leaves
import BtcLean.Impl.ISA.BlockRules.Sizes

/-!
  # The rule for the witness commitment of a block

  The code looks at the witness of the first input of the coinbase transaction.
  It hashes the root of the tree and the witness item behind each other.

  Checked claims:
  * `plain_iff`: a transaction without witness data has only empty witnesses.
  * `reserved_one`, `reserved_none`: the reserved value is the only item, and it
    has 32 bytes.
  * `count_le_size`: a block has no more transactions than bytes.
  * `commits_iff`: the comparison of the code decides the rule.
-/

namespace BtcLean.Impl.ISA.BlockRules

open BtcLean.Serialize (Codec)

/-- A transaction without witness data has only empty witnesses. -/
theorem plain_iff (tx : Tx) : tx.isSegWit = false ↔ ∀ x ∈ slots tx, x.witness.val = [] := by
  rw [← carries_iff, carries, List.any_eq_false]
  simp

variable {tx : Tx} {x : SegwitInput} {xs : List SegwitInput} {rest : List Tx}
  {b : BtcLean.Block}

/-- The reserved value of a transaction whose first input has one item. -/
theorem reserved_one (first : slots tx = x :: xs) {item} (one : x.witness.val = [item]) :
    tx.witnessReservedValue? = Bytes.ofListExact? item.val := by
  cases tx with
  | legacy body h =>
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp (first ▸ List.mem_cons_self : x ∈ slots (.legacy body h))
    cases one
  | empty => cases first
  | segwit version ins outs lock h =>
    change ins.val = x :: xs at first
    simp only [Tx.witnessReservedValue?, first, one]

/-- Without one item there is no reserved value. -/
theorem reserved_none (first : slots tx = x :: xs) (many : x.witness.val.length ≠ 1) :
    tx.witnessReservedValue? = none := by
  cases tx with
  | legacy => rfl
  | empty => rfl
  | segwit version ins outs lock h =>
    change ins.val = x :: xs at first
    simp only [Tx.witnessReservedValue?, first]
    split
    · next eq => exact absurd (by rw [eq]; rfl) many
    · rfl

/-- The comparison of the code decides the rule. -/
theorem commits_iff (txs : b.txs.val = tx :: rest) {c v : Bytes 32}
    (found : tx.recordedWitnessCommitment? = some c) (value : tx.witnessReservedValue? = some v) :
    b.witnessCommits ↔
      Sha256.sha256d ((Merkle.root (leaves true b.txs.val)).bytes ++ v.val) = c.val := by
  have root : b.witnessRoot = Merkle.root (leaves true b.txs.val) := by
    rw [leaves_witness (by rw [txs]; exact List.cons_ne_nil _ _)]
    rfl
  simp only [Block.witnessCommits, Block.witnessReservedValue?, Block.recordedWitnessCommitment?,
    txs, List.head?_cons, Option.bind_some, found, value, Option.some.injEq, exists_eq_left']
  rw [root, txs, Subtype.ext_iff]
  exact eq_comm

/-- Without a reserved value the rule fails. -/
theorem not_commits (txs : b.txs.val = tx :: rest) (none : tx.witnessReservedValue? = none) :
    ¬b.witnessCommits := by
  rintro ⟨v, some, -⟩
  rw [Block.witnessReservedValue?, txs, List.head?_cons, Option.bind_some, none] at some
  cases some

/-- Each transaction has at least one byte. -/
theorem count_le_size (b : BtcLean.Block) : b.txs.val.length ≤ b.size := by
  rw [block_size]
  have := List.length_le_sum_of_one_le (b.txs.val.map fun tx => (Codec.encode tx).length)
    fun n mem => by
      obtain ⟨tx, -, rfl⟩ := List.mem_map.mp mem
      rw [size_eq_sum, strippedSize_eq_sum]
      omega
  rw [List.length_map] at this
  omega

end BtcLean.Impl.ISA.BlockRules
