import BtcLean.Impl.ISA.RV64.Chain.Go.IndexAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Keep

/-!
  # The tree of headers in btcd's block index

  The map of the index gives the node of each known block. The parents of a node
  make the chain that ends with this block. The chain of an unknown block is
  empty, and the map has the nil pointer for it.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic

/-- The address `f k` belongs to the block with the key `k`. The chain that ends
with the block `H` has the headers `T H`. -/
structure TreeAt (G : Program) (S : Given) (f : List (BitVec 8) → Word)
    (T : Hash256 → List BlockHeader) : Prop where
  /-- The chain of each block. -/
  chain : ∀ H, ChainAt G S (f (hashKey H)) (T H)
  /-- No function changes the status of a known block. -/
  status : ∀ H, T H ≠ [] → Within S.I (f (hashKey H) + 112#64, 1)
  /-- The parent of a node is the node of the previous block. -/
  link : ∀ H x y l, T H = x :: y :: l →
    readLE S.start (f (hashKey H)) 8 = f (hashKey x.prevBlockHash)

/-- The status of the block `H`. -/
def statusOf (S : Given) (f : List (BitVec 8) → Word) (H : Hash256) : Word :=
  readLE S.start (f (hashKey H) + 112#64) 1

end BtcLean.Impl.ISA.RV64.Go
