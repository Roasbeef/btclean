import BtcLean.Impl.ISA.RV64.Chain.BlockIndex
import BtcLean.Impl.ISA.RV64.Chain.HeaderInsert
import BtcLean.Impl.ISA.RV64.Chain.IndexAdd.Wrote
import BtcLean.Impl.ISA.RV64.Chain.IndexBest
import BtcLean.Impl.ISA.RV64.Chain.IndexSet

/-!
  # The result of `AddToBlockIndex` for a new header on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus.Pow (coreChainWork)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The bytes of the new node `z` that the program does not write any more: the block hash and
the hash code, and in the index entry the pointers, the height, the work and the header. -/
def entrySeal (z : Word) : List (Word × Nat) :=
  [(z + 8#64, 32), (z + 192#64, 8), (z + 40#64, 28), (z + 80#64, 32), (z + 132#64, 48)]

/-- The memory after the function made the node `z` for the header `x` on top of the branch
`rest`. The memory was `m` at the start and the best entry was `best`. The pointer to the best
entry is at `a`. The table has the array for `n'` buckets at `c`, and the blocks `gone` were
returned. Of the memory in use, only the ranges `W` have changed. The steps so far requested
at most `d` units from the allocator. -/
structure NewEntry (p : Permissions) (H : Heap (Data p)) (M b : Word) (n : Nat) (ks : List Word)
    (name : Word → Hash256) (t : Shape) (key : Word → Word) (x : BlockHeader) (rest : Branch)
    (best a : Word) (m : Memory) (z c : Word) (n' : Nat) (ks' : List Word)
    (gone W : List (Word × Nat)) (d : Nat) (out : Memory) : Prop where
  /-- Read-only bytes are the same. -/
  same : Frozen p m out
  /-- The program may use the node. -/
  own : Owned p.readable p.writable 16 (z, 200)
  /-- The node is a block. -/
  live : H.block out z 200
  /-- The block was not in use. -/
  fresh : Unused H m (z, 200)
  /-- The nodes of the table. -/
  perm : ks'.Perm (z :: ks)
  /-- The old array was returned, or no block. -/
  old : gone = [] ∨ gone = oldArray (M + 480#64) b n
  /-- The array is the old one or new. -/
  array : c = b ∧ n' = n ∨ Unused H m (c, 8 * n')
  /-- What the function changed. The entries in the other nodes do not belong to it. -/
  since : Since H gone W d m out
  /-- The table has the block hash of the header. -/
  table : TableAt (p.sealed (entrySeal z)) H (M + 480#64) c n' ks'
    (Function.update name z x.hash) out
  /-- The new entry. -/
  entry : EntryAt (p.sealed (entrySeal z)) (z + 40#64) x rest out
  /-- The number of transactions in the block is not known. -/
  count : readLE out (z + 112#64) 4 = 0#64
  /-- Nor is the number of transactions up to the block. -/
  total : readLE out (z + 120#64) 8 = 0#64
  /-- The status is "valid tree". The block has no data and has not failed. -/
  status : readLE out (z + 128#64) 4 = 2#64
  /-- The best entry. -/
  slot : readLE out a 8 = nextBest m best (z + 40#64) (coreChainWork (x :: rest.headers))
  /-- The set of changed entries has the new entry. The function made its node when the new
  table was in use, together with the memory of the caller except for the old array. -/
  set : ∃ mid, Joined p H (M + 128#64) t key (z + 40#64) mid out ∧
    (∀ q ∈ tableParts (M + 480#64) c n' ks', H.Owned mid q.1 q.2) ∧
      ∀ a k, H.Owned m a k → (∀ q ∈ gone, Apart q (a, k)) → H.Owned mid a k

end BtcLean.Impl.ISA.RV64.Chain
