import BtcLean.Block.BlockHash

/-!
  # Blocks that btcd accepts without checking their scripts

  btcd skips the scripts of a block if the best header chain contains it and reaches a checkpoint
  at or above its height. The checkpoint names the block that the chain has at its height.

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.BlockRules


/-- The chain `best`, which starts with its last block, has the block of a checkpoint of
`points` at or above the height `height`. A checkpoint is a height and the hash of a block. -/
def CheckpointAbove (points : List (Nat × Hash256)) (best : List BlockHeader)
    (height : Nat) : Prop :=
  ∃ p ∈ points, height ≤ p.1 ∧ ∃ h, best.reverse[p.1]? = some h ∧ h.hash = p.2

end BtcLean.Impl.ISA.BlockRules
