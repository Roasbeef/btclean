import BtcLean.Impl.ISA.RV64.Chain.Go.NewCaches
import BtcLean.Impl.ISA.X86.Chain.Go.ListedBlock

/-!
  # The list of a block after btcd's checkBlockSanity on x86-64

  The function makes the list of transactions if the block has none, and it fills some
  caches in the new structures. A caller can use the list as an input afterwards.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Fresh NewCaches boxCells boxRanges listedRanges)
open BtcLean.Impl.ISA.Symbolic

/-- The structure at `a` has got a list since the memory `m`. The array is at `d` and the
structures are at `bs`. The cached values are in the ranges `new`. -/
structure FirstList (G : Program) (S : Given) (m heap : Memory) (a : Word) (b : BtcLean.Block)
    (d : Word) (bs : List Word) (new : List (Word × Nat)) : Prop where
  /-- The block has a complete list. -/
  block : BlockBoxAt G (S.keep heap (listedRanges a d b.txs.val.length bs)) a b
  /-- The address of the array. -/
  ptr : readLE heap (a + 72#64) 8 = d
  /-- The addresses of the structures. -/
  slots : ∀ i < b.txs.val.length, bs[i]? = some (readLE heap (d + BitVec.ofNat 64 (8 * i)) 8)
  /-- The array and the structures are new. -/
  fresh : ∀ s ∈ (d, 8 * b.txs.val.length) :: boxRanges bs, Fresh G.base m heap [] s
  /-- The caches do not meet the inputs of the caller. -/
  away : ∀ s ∈ boxCells bs, Away s (listedRanges a d b.txs.val.length bs)
  /-- The caches do not overlap. -/
  apart : (boxCells bs).Pairwise Apart
  /-- The caches. -/
  caches : NewCaches G.base m [] bs b.txs.val new heap

end BtcLean.Impl.ISA.X86.Go
