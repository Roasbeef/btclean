import BtcLean.Impl.ISA.RV64.Chain.BlockIndex
import BtcLean.Impl.ISA.RV64.Chain.EntrySet.PointersAt
import BtcLean.Impl.ISA.RV64.Chain.Hasher
import BtcLean.Impl.ISA.RV64.Chain.IndexAdd.Cover
import BtcLean.Impl.ISA.RV64.Chain.IndexAdd.Frame

/-!
  # The conditions of `AddToBlockIndex` in Core on RV64

  The block manager has the set of changed entries at offset 120. Its header is at offset
  128. The table of all headers is at offset 480.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The memory of the header table and of the set of changed entries. -/
def indexParts (M b : Word) (n : Nat) (ks : List Word) (t : Shape) : List (Word × Nat) :=
  (M + 480#64, 56) :: (tableParts (M + 480#64) b n ks ++ setParts (M + 128#64) t.list)

/-- What the function needs. The block manager is at `M`. The header `x` belongs on top of
the branch `rest`. The entry with the most work is at `best`. -/
structure IndexSite (p : Permissions) (lib : Library) (H : Heap (Data p)) (M b : Word) (n : Nat)
    (ks : List Word) (name : Word → Hash256) (t : Shape) (key : Word → Word) (x : BlockHeader)
    (rest : Branch) (best cell : Word) (r : Nat → Word) (m : Memory) : Prop where
  /-- The guard and the library. -/
  host : Host p lib cell m
  /-- The code of the function. -/
  code : Linked p CoreIndexRV64.image m
  /-- The code for headers. -/
  header : Linked p CoreHeaderRV64.image m
  /-- The code for numbers of 256 bits. -/
  uint : Linked p CoreUintRV64.image m
  /-- The code of the hash. -/
  hasher : Linked p hasherImage m
  /-- The library functions. -/
  cover : IndexCover p lib H
  /-- The return address. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack. -/
  stack : Owned p.readable p.writable 16 (r 2 - 5088#64, 5088)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 2 - 5088#64) 5088
  /-- The table of all headers. -/
  table : TableAt p H (M + 480#64) b n ks name m
  /-- There is room for one more node. -/
  more : ks.length + 1 < 2 ^ 22
  /-- The set of changed entries. -/
  set : PointersAt p H (M + 128#64) t key m
  /-- The parts of the set are apart from the table. -/
  setGap : ∀ s ∈ setParts (M + 128#64) t.list,
    ∀ q ∈ (M + 480#64, 56) :: tableParts (M + 480#64) b n ks, Apart s q
  /-- The program may change the pointer to the best entry. -/
  slot : Owned p.readable p.writable 8 (r 12, 8)
  /-- The pointer is in use. -/
  slotTaken : H.Owned m (r 12) 8
  /-- The best entry. -/
  slotValue : readLE m (r 12) 8 = best
  /-- Its work, if there is such an entry. -/
  bestWork : best ≠ 0#64 → Given p 4 (best + 40#64, 32)
  /-- The pointer is apart from the table and the set. -/
  slotGap : ∀ q ∈ indexParts M b n ks t, Apart (r 12, 8) q
  /-- The stack is apart from the pointer, the table and the set. -/
  gap : ∀ q ∈ (r 12, 8) :: indexParts M b n ks t, Apart (r 2 - 5088#64, 5088) q
  /-- The header. -/
  head : HeaderAt p (r 11) x m
  /-- The branch below. -/
  chain : BranchAt p rest m
  /-- The height fits a signed number of 32 bits. -/
  small : rest.length < 2 ^ 31
  /-- The table has the previous header, or the branch is empty. -/
  parent : x.prevBlockHash ∉ ks.map name ∧ rest = [] ∨
    ∃ y ∈ ks, name y = x.prevBlockHash ∧ rest.tip = y + 40#64 ∧ rest ≠ []
  /-- The header is not its own predecessor. -/
  proper : x.hash ≠ x.prevBlockHash
  /-- The first argument is the block manager. -/
  r10 : r 10 = M
  /-- The allocator can grant the node, a larger array and a node of the set. -/
  room : ∃ k, H.room m (k + (units (8 * (4 * ks.length + 32)) + 2))

end BtcLean.Impl.ISA.RV64.Chain
