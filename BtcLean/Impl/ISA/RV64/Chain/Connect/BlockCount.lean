import BtcLean.Impl.ISA.RV64.Chain.CheckBlock
import BtcLean.Impl.ISA.RV64.Chain.TxStart

/-!
# The number of transactions in a checked block

The vectors of `ConnectBlock` have one entry for each transaction. The bound for the size of a block
keeps them small.

Checked claims:

* `count_size`: every transaction has at least four bytes.
* `checked_count`: a block that passes `CheckBlock` has a transaction, and 296 bytes for each
  transaction fit into one block of the allocator.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (checkBlockRule checkBlockRule_check_iff)
open BtcLean.Serialize (Codec)

/-- Every transaction has at least four bytes. -/
theorem count_size (b : BtcLean.Block) : 4 * b.txs.val.length ≤ b.strippedSize := by
  rw [Block.strippedSize_eq]
  have each : ∀ l : List Tx,
      4 * l.length ≤ (l.map fun tx => (Codec.encode tx.body).length).sum := by
    intro l
    induction l with
    | nil => exact Nat.le_refl _
    | cons tx l ih =>
      have := stripped_parts tx
      unfold Tx.strippedSize at this
      rw [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have := each b.txs.val
  omega

/-- The bounds for a block that passes `CheckBlock`. -/
theorem checked_count {b : BtcLean.Block} (pass : checkBlockRule.check b = true) :
    0 < b.txs.val.length ∧ 296 * b.txs.val.length ≤ largeLimit := by
  obtain ⟨some, -, small⟩ := ((checkBlockRule_check_iff b).mp pass).1
  have := count_size b
  refine ⟨List.length_pos_iff.mpr some, ?_⟩
  unfold Consensus.witnessScaleFactor Consensus.maxBlockWeight at small
  unfold largeLimit
  omega

end BtcLean.Impl.ISA.RV64.Chain
