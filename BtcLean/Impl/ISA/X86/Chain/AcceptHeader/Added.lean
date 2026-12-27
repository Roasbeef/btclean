import BtcLean.Impl.ISA.RV64.Chain.IndexGrown
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Refused

/-!
  # The result of `AcceptBlockHeader` for a new header in Core on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Consensus.Pow (coreChainWork)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.RV64.Chain (HeaderIndex HeaderIndexAt Since Unused entrySeal nextBest
  oldArray)
open Wide

/-- The function has made the entry in the node `z` for the header `x`, on top of the entry in
the node `y`. The index `J` has this entry and holds for a program that never writes it again.
The new entry is the best one if it has more work than the best entry had. Since the memory `m`
at the start only the ranges `R` and new blocks have changed, and the old array of the table may
have been returned. The caller has the entry. -/
structure Added (p : Permissions) (H : Heap (UserData p)) (c : Word) (I J : HeaderIndex)
    (x : BlockHeader) (y z : Word) (gone R : List (Word × Nat)) (d : Nat) (r : Nat → Word)
    (m out : Memory) : Prop where
  /-- Read-only bytes are the same. -/
  same : Frozen (user p) m out
  /-- The changes. -/
  since : Since H gone R d m out
  /-- The caller has the entry. -/
  given : r 1 ≠ 0#64 → readLE out (r 1) 8 = z + 40#64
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
  index : HeaderIndexAt ((user p).sealed (entrySeal z)) H c J out

end BtcLean.Impl.ISA.X86.Chain.AcceptHeader
