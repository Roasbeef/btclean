import BtcLean.Block.BlockHash
import BtcLean.Impl.ISA.RV64.Chain.Go.Slice
import BtcLean.Impl.ISA.RV64.Chain.Go.Text

/-!
  # The checkpoints of a BlockChain of btcd in memory

  A BlockChain starts with the slice of its checkpoints. A checkpoint has 16 bytes: a height of
  32 bits and a pointer to the hash of a block.

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic

/-- The BlockChain at `b` has the checkpoints `points`. -/
structure CheckpointsAt (G : Program) (S : Given) (b : Word)
    (points : List (Nat × Hash256)) : Prop where
  /-- The slice can be read. -/
  shown : Shown G.p.readable 8 (b, 16)
  /-- No function changes it. -/
  own : Within S.I (b, 16)
  /-- Its length. -/
  size : readLE S.start (b + 8#64) 8 = BitVec.ofNat 64 points.length
  /-- There are few checkpoints. -/
  few : points.length < 2 ^ 31
  /-- The elements can be read. -/
  cells : Shown G.p.readable 8 (S.data b, 16 * points.length)
  /-- No function changes them. -/
  inner : Within S.I (S.data b, 16 * points.length)
  /-- The heights fit a signed number of 32 bits. -/
  low : ∀ p ∈ points, p.1 < 2 ^ 31
  /-- The height of each checkpoint. -/
  height : ∀ i (lt : i < points.length),
    readLE S.start (S.data b + BitVec.ofNat 64 (16 * i)) 4 = BitVec.ofNat 64 points[i].1
  /-- The pointer to the hash is not nil. -/
  some : ∀ i < points.length,
    readLE S.start (S.data b + BitVec.ofNat 64 (16 * i + 8)) 8 ≠ 0#64
  /-- The hash of each checkpoint. -/
  hash : ∀ i (lt : i < points.length),
    Text G S (readLE S.start (S.data b + BitVec.ofNat 64 (16 * i + 8)) 8) points[i].2.bytes

end BtcLean.Impl.ISA.RV64.Go
