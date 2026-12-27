import BtcLean.Impl.ISA.RV64.Chain.BtcdLock
import BtcLean.Impl.ISA.RV64.Chain.Go.Freeze
import BtcLean.Impl.ISA.RV64.Chain.Go.IndexView
import BtcLean.Impl.ISA.RV64.Chain.Go.TreeAt
import BtcLean.Impl.ISA.RV64.Chain.Go.ViewIn
import BtcLean.Impl.ISA.RV64.Chain.HeaderStore
import BtcLean.Impl.ISA.RV64.Chain.HeaderTree

/-!
  # The block index and the header chain of btcd in memory

  This is the state between two headers. maybeAcceptBlockHeader starts with it
  and leaves it behind.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus
open Go

/-- The index at `i` has the blocks of the tree `T`. The view at `v` has the
header chain that ends with the block `H`. No lock is taken. -/
structure HeadersAt (G : Program) (V : IndexView) (P : HeaderChainParams) (S : Given) (m : Memory)
    (i v : Word) (s : HeaderStore) (T : Hash256 → List BlockHeader) (H : Hash256) : Prop where
  /-- The lock of the index is free. -/
  lock : LockAt m (i + 24#64) 0#64 0#64 0#64
  /-- The lock of the view is free. -/
  free : readLE m v 4 = 0#64
  /-- The index always uses the same map. -/
  pointer : Within S.I (i + 48#64, 8)
  /-- The map has the node of each block. -/
  nodes : V.nodes m (readLE S.start (i + 48#64) 8) s.map s.node s.count
  /-- The set has the nodes that the database does not have yet. -/
  marks : V.marks m (readLE m (i + 56#64) 8) s.marks s.dirty
  /-- They are nodes of known blocks. -/
  dirty : ∀ a ∈ s.dirty, ∃ K, T K ≠ [] ∧ a = s.node (hashKey K)
  /-- The nodes and their chains. -/
  tree : TreeAt G S s.node T
  /-- The chains form a tree. -/
  heads : HeaderTree P T
  /-- The view. -/
  view : ViewIn G S m v s.array (s.node (hashKey H)) s.room (T H)
  /-- The block at its end is known. -/
  some : T H ≠ []
  /-- The array is small. -/
  few : s.room < 2 ^ 30
  /-- The program may write it. -/
  array : Owned G.p.readable G.p.writable 8 (s.array, 8 * s.room)
  /-- It meets neither the map nor the set. -/
  apart : Away (s.array, 8 * s.room) (s.map ++ s.marks)
  /-- The map does not meet the set. -/
  apart' : ∀ r ∈ s.map, Away r s.marks
  /-- No range of the storage is on the stack. -/
  off : ∀ r ∈ s.ranges, Off G r

/-- The database does not have the block `K` yet. -/
def HeaderStore.waits (s : HeaderStore) (K : Hash256) : Prop := s.node (hashKey K) ∈ s.dirty

end BtcLean.Impl.ISA.RV64.Chain
