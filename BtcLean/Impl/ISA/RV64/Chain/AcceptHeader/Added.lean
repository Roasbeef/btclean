import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.IndexCall
import BtcLean.Impl.ISA.RV64.Chain.IndexGrown

/-!
  # The result of `AcceptBlockHeader` for a new header in Core on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Consensus.Pow (coreChainWork)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open CoreSpend (Data)
open Wide

/-- The function has made the entry in the node `z` for the header `x`, on top of the entry in
the node `y`. The index `J` has this entry and holds for a program that never writes it again.
The new entry is the best one if it has more work than the best entry had. Since the memory `m`
at the start only the ranges `R` and new blocks have changed, and the old array of the table may
have been returned. The function is about to return true, and the caller has the entry. -/
structure Added (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell c : Word)
    (I J : HeaderIndex) (x : BlockHeader) (y z : Word) (gone R : List (Word × Nat)) (d : Nat)
    (r : Nat → Word) (m : Memory) (v : Nat → Word) (out : Memory) : Prop where
  /-- The registers in front of the epilogue. -/
  leaving : Leaving cell r v 1#64
  /-- The frame. -/
  frame : Frame p lib cell r out
  /-- Read-only bytes are the same. -/
  same : Frozen p m out
  /-- The changes. -/
  since : Since H gone R d m out
  /-- The caller has the entry. -/
  given : r 13 ≠ 0#64 → readLE out (r 13) 8 = z + 40#64
  /-- The returned blocks. -/
  old : gone = [] ∨ gone = oldArray (c + 2528#64) I.array I.buckets
  /-- The node was not in use. -/
  fresh : Unused H m (z, 200)
  /-- The index has one more node. -/
  nodes : J.nodes.Perm (z :: I.nodes)
  /-- The headers. -/
  head : J.head = Function.update I.head z x
  /-- The branches. -/
  below : J.below = Function.update I.below z (I.branch y)
  /-- The set of failed entries. -/
  failed : J.failed = I.failed ∧ J.failedKey = I.failedKey
  /-- The best entry. -/
  best : J.best = nextBest m I.best (z + 40#64) (coreChainWork (x :: (I.branch y).headers))
  /-- The status is "valid tree". The block has no data and has not failed. -/
  status : readLE out (z + 128#64) 4 = 2#64
  /-- The index. -/
  index : HeaderIndexAt (p.sealed (entrySeal z)) H c J out

end BtcLean.Impl.ISA.RV64.Chain.AcceptHeader
