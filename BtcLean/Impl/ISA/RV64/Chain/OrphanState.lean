import BtcLean.Impl.ISA.RV64.Chain.BlocksAt
import BtcLean.Impl.ISA.RV64.Chain.HoldGrant
import BtcLean.Impl.ISA.RV64.Chain.OrphanBounds
import BtcLean.Impl.ISA.RV64.Chain.OrphanLibrary
import BtcLean.Impl.ISA.RV64.Chain.OrphanReady

/-!
  # The state of btcd's processOrphans between two blocks

  Checked claims: none. This module has the state.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The function runs in the site `H` and owns the ranges `F`. The blocks of `es` can still wait
in the pool `P`. The index has at most `count` coins in the cache and `nodes` nodes. -/
structure OrphanState (G : Program) (V : IndexView) (C : CoinView) (O : OrphanView) (S : Given)
    (H : HoldSite) (F : List (Word × Nat)) (s : BestStore) (t : Word) (W : Word → Word)
    (c : CoinState) (f : List (BitVec 8) → Word) (T : Hash256 → List BlockHeader)
    (ms os : List (Word × Nat)) (k : Nat) (P : Orphans) (es : List Orphan) (count nodes : Nat)
    (depth e : Nat) (q : Nat → Word) (m : Memory) : Prop where
  /-- It owns the best chain and its own ranges. -/
  run : HoldRun G V C S H F [] s t (C.after c.chain).headers W c depth e q m
  /-- The memory at the start of the next part. -/
  base : H.base = m
  /-- The blocks. -/
  blocks : BlocksAt G V C S m H.b H.i H.v s t c W f T ms k
  /-- The index, the waiting blocks and the pool. It may write them. -/
  grants : Grants G S H (ms ++ (es.flatMap Orphan.cells ++ os))
  /-- Each of these is old storage of the function, or it is new. -/
  origin : ∀ r ∈ ms ++ (es.flatMap Orphan.cells ++ os), Fresh G H.entry.mem m H.old r
  /-- The orphan pool. -/
  pool : O.holds S m H.b os P
  /-- Each block of the pool is one of `es`. -/
  listed : ∀ K x B, P K = some (x, B) → ∃ o ∈ es, o.x = x ∧ o.block = B ∧ B.header.hash = K
  /-- They are ready. -/
  ready : ∀ o ∈ es, OrphanReady G C S m H.b c.stored o
  /-- The index does not meet the pool or a waiting block. -/
  far : ∀ r ∈ ms, Away r (es.flatMap Orphan.cells ++ os)
  /-- The waiting blocks do not meet the pool. -/
  far' : ∀ o ∈ es, ∀ r ∈ o.cells, Away r os
  /-- They do not meet each other, and their hashes differ. -/
  apart : es.Pairwise fun a d => (∀ r ∈ a.cells, Away r d.cells) ∧
    a.block.header.hash ≠ d.block.header.hash
  /-- The function owns the fields of the waiting blocks. -/
  fields : ∀ o ∈ es, o.field ∈ F ∧ o.field ∈ H.old
  /-- A header with the hash of a waiting block is its header. -/
  headers : ∀ o ∈ es, ∀ h l, T o.block.header.hash = h :: l → h = o.block.header
  /-- The number of coins in the cache. -/
  coins : c.count ≤ count
  /-- The number of nodes. -/
  size : k ≤ nodes
  /-- No node is left to save. -/
  clean : s.dirty = ∅
  /-- The best chain is short. -/
  short : c.chain.length < 2 ^ 27
  /-- The function has the lock. -/
  taken : LockAt m (H.b + 124#64) 1#64 0xc0000000#64 0#64

end BtcLean.Impl.ISA.RV64.Chain
