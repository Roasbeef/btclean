import BtcLean.Consensus.BlockMerkle
import BtcLean.Consensus.BlockStateless
import BtcLean.Impl.ISA.BlockRules.Sizes

/-!
  # btcd's checks of a block behind its header

  btcd's `checkBlockSanity` rejects a block with two equal transaction ids.
  Core's `CheckBlock` rejects only a merkle tree with two equal neighbours. A
  tree of this kind comes from equal ids, or two pairs of nodes in one of its
  levels collide.

  Checked claims:
  * `bodyChecked_iff`: btcd's checks are the rules of `checkBlockRule`, the
    merkle root and distinct ids.
  * `foldLevel_nodup`, `mutated_nodup`: distinct ids do not set Core's flag,
    unless two pairs of nodes in one level of the block's tree collide.
  * `BodyChecked.merkleChecked`: a block that passes btcd's checks passes
    Core's `CheckMerkleRoot`, or its tree has such a collision.
  * `bodyChecked_of_rules`: a block with distinct ids that passes Core's checks
    passes btcd's checks.
  * `tx_size_le`, `script_size_le`: a transaction is not larger than its block,
    and a script is not larger than its transaction.
  * `sigOps_le_size`: the bound for the number of signature operations.
-/

namespace BtcLean.Impl.ISA.BlockRules

open BtcLean.Impl.BitcoinCore
open BtcLean.Merkle
open BtcLean.Serialize (Codec)
open Script

/-- The checks of btcd's `checkBlockSanity` behind those of the header. -/
structure BodyChecked (b : Block) : Prop where
  /-- The block has transactions and is not too large. -/
  length : b.LengthWithinLimits
  /-- The first transaction is a coinbase. -/
  first : b.FirstIsCoinbase
  /-- No other transaction is one. -/
  later : b.NoLaterCoinbase
  /-- Each transaction passes `CheckTransaction`. -/
  each : b.AllCheckTransaction
  /-- The header has the merkle root of the ids. -/
  root : Merkle.root (b.txs.val.map Tx.txid) = b.header.merkleRoot
  /-- The ids are distinct. -/
  unique : (b.txs.val.map Tx.txid).Nodup
  /-- There are not too many signature operations. -/
  sigOps : Consensus.LegacySigOpCountWithinLimit Tx.legacySigOpCount b.txs.val

/-- These are the rules of `checkBlockRule`, the merkle root and distinct ids. -/
theorem bodyChecked_iff (b : Block) : BodyChecked b ↔
    Consensus.checkBlockRule.check b = true ∧
      Merkle.root (b.txs.val.map Tx.txid) = b.header.merkleRoot ∧
        (b.txs.val.map Tx.txid).Nodup := by
  rw [Consensus.checkBlockRule_check_iff]
  exact ⟨fun h => ⟨⟨h.length, h.first, h.later, h.each, h.sigOps⟩, h.root, h.unique⟩,
    fun ⟨⟨a, b, c, d, e⟩, f, g⟩ => ⟨a, b, c, d, f, g, e⟩⟩

/-- The nodes of a level in the pairs that are hashed. The last node of an odd
number is hashed with itself. -/
def pairs : List Hash256 → List (Hash256 × Hash256)
  | [] => []
  | [x] => [(x, x)]
  | x :: y :: rest => (x, y) :: pairs rest

/-- The next level has the hashes of the pairs. -/
theorem foldLevel_pairs : ∀ xs : List Hash256,
    foldLevel xs = (pairs xs).map fun p => combine p.1 p.2
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by rw [foldLevel, pairs, List.map_cons, foldLevel_pairs rest]

/-- Two pairs of one level of the merkle tree over these nodes are different
and have the same hash. This is a collision of SHA-256 that the block shows. -/
def TreeCollides : List Hash256 → Prop
  | [] => False
  | [_] => False
  | x :: y :: rest =>
    (∃ p ∈ pairs (x :: y :: rest), ∃ q ∈ pairs (x :: y :: rest),
      Sha256.Collision (p.1.val ++ p.2.val) (q.1.val ++ q.2.val)) ∨
      TreeCollides (foldLevel (x :: y :: rest))
  termination_by xs => xs.length
  decreasing_by simp [foldLevel_length]; omega

/-- The first nodes of the pairs are nodes of the level. -/
private theorem pairs_firsts : ∀ xs : List Hash256, ((pairs xs).map Prod.fst).Sublist xs
  | [] => .slnil
  | [_] => .refl _
  | _ :: y :: rest => .cons_cons _ (.cons y (pairs_firsts rest))

/-- Distinct nodes have distinct parents. -/
theorem foldLevel_nodup {xs : List Hash256} (h : xs.Nodup)
    (hard : ¬∃ p ∈ pairs xs, ∃ q ∈ pairs xs,
      Sha256.Collision (p.1.val ++ p.2.val) (q.1.val ++ q.2.val)) : (foldLevel xs).Nodup := by
  rw [foldLevel_pairs]
  refine List.Nodup.map_on (fun p one q two eq => ?_)
    (List.Nodup.of_map _ (h.sublist (pairs_firsts xs)))
  rcases combine_binding eq with ⟨left, right⟩ | bad
  · exact Prod.ext left right
  · exact absurd ⟨p, one, q, two, bad⟩ hard

/-- Distinct nodes have no equal neighbours. -/
private theorem levelMutation_nodup : ∀ {xs : List Hash256}, xs.Nodup → levelMutation xs = false
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: rest, h => by
    rw [List.nodup_cons, List.nodup_cons] at h
    have ne : (x == y) = false := beq_eq_false_iff_ne.mpr fun eq => h.1 (by simp [eq])
    rw [levelMutation, ne, levelMutation_nodup h.2.2]
    rfl

/-- Distinct ids do not set Core's flag. -/
theorem mutated_nodup (xs : List Hash256) (h : xs.Nodup) (hard : ¬TreeCollides xs) :
    (computeMerkleRoot xs).2 = false :=
  match xs with
  | [] => by simp [computeMerkleRoot]
  | [_] => by simp [computeMerkleRoot]
  | x :: y :: rest => by
    rw [TreeCollides, not_or] at hard
    have ih := mutated_nodup (foldLevel (x :: y :: rest)) (foldLevel_nodup h hard.1) hard.2
    rw [computeMerkleRoot]
    simp only [levelMutation_nodup h, ih, Bool.or_self]
  termination_by xs.length
  decreasing_by simp [foldLevel_length]; omega

/-- A block that passes btcd's checks passes Core's check of the merkle root. -/
theorem BodyChecked.merkleChecked {b : Block} (h : BodyChecked b) :
    b.MerkleChecked ∨ TreeCollides (b.txs.val.map Tx.txid) := by
  by_cases hard : TreeCollides (b.txs.val.map Tx.txid)
  · exact .inr hard
  · exact .inl ((Block.merkleChecked_iff b).mpr ⟨h.root, mutated_nodup _ h.unique hard⟩)

/-- A block with distinct ids that passes Core's checks passes btcd's checks. -/
theorem bodyChecked_of_rules {b : Block} (rule : Consensus.checkBlockRule.check b = true)
    (merkle : b.MerkleChecked) (unique : (b.txs.val.map Tx.txid).Nodup) : BodyChecked b :=
  (bodyChecked_iff b).mpr ⟨rule, ((Block.merkleChecked_iff b).mp merkle).1, unique⟩

/-- A transaction is not larger than its block. -/
theorem tx_size_le {b : Block} {tx : Tx} (mem : tx ∈ b.txs.val) :
    tx.strippedSize ≤ b.strippedSize ∧ (Codec.encode tx).length ≤ b.size := by
  rw [block_strippedSize, block_size]
  have one : tx.strippedSize ≤ (b.txs.val.map Tx.strippedSize).sum :=
    List.single_le_sum (by simp) _ (List.mem_map.mpr ⟨tx, mem, rfl⟩)
  have two : (Codec.encode tx).length ≤
      (b.txs.val.map fun tx => (Codec.encode tx).length).sum :=
    List.single_le_sum (by simp) _ (List.mem_map.mpr ⟨tx, mem, rfl⟩)
  omega

/-- The scripts are a part of the transaction. -/
theorem script_size_le (tx : Tx) :
    (∀ i ∈ tx.body.inputs.val, i.scriptSig.code.val.length ≤ tx.strippedSize) ∧
      ∀ o ∈ tx.body.outputs.val, o.scriptPubKey.code.val.length ≤ tx.strippedSize := by
  have ins : ((slots tx).map fun s => inputSize s.input) =
      tx.body.inputs.val.map inputSize := by rw [← slots_inputs, List.map_map]; rfl
  rw [strippedSize_eq_sum, ins]
  constructor
  · intro i mem
    have : inputSize i ≤ (tx.body.inputs.val.map inputSize).sum :=
      List.single_le_sum (by simp) _ (List.mem_map.mpr ⟨i, mem, rfl⟩)
    simp only [inputSize, textSize] at this ⊢
    omega
  · intro o mem
    have : outputSize o ≤ (tx.body.outputs.val.map outputSize).sum :=
      List.single_le_sum (by simp) _ (List.mem_map.mpr ⟨o, mem, rfl⟩)
    simp only [outputSize, textSize] at this ⊢
    omega

/-- A sum is at most a multiple of another sum. -/
private theorem sum_le_mul {α : Type} (f g : α → Nat) (k : Nat) (h : ∀ x, f x ≤ k * g x)
    (xs : List α) : (xs.map f).sum ≤ k * (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add (h x) ih

/-- The bound for the number of signature operations. -/
theorem sigOps_le_size (tx : Tx) : tx.legacySigOpCount ≤ 20 * tx.strippedSize := by
  have ins : ((slots tx).map fun s => inputSize s.input) =
      tx.body.inputs.val.map inputSize := by rw [← slots_inputs, List.map_map]; rfl
  have one := sum_le_mul (fun i : TxIn => sigOpCount false i.scriptSig.code.val) inputSize 20
    (fun i => (sigOpCount_le_length _ _).trans (by simp only [inputSize, textSize]; omega))
    tx.body.inputs.val
  have two := sum_le_mul (fun o : TxOut => sigOpCount false o.scriptPubKey.code.val) outputSize 20
    (fun i => (sigOpCount_le_length _ _).trans (by simp only [outputSize, textSize]; omega))
    tx.body.outputs.val
  rw [strippedSize_eq_sum, ins, Tx.legacySigOpCount]
  omega

end BtcLean.Impl.ISA.BlockRules
