import BtcLean.Impl.ISA.RV64.Chain.IndexAdd.NewEntry
import BtcLean.Impl.ISA.X86.Chain.IndexAdd.Wrote

/-!
  # The result of `AddToBlockIndex` for a new header on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Consensus.Pow (coreChainWork)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding Host IndexFrame IndexSite IndexCover insertParts wroteParts
  entryParts lateParts EntryRun EntryLinked bestParts joinParts NewEntry
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The memory after the function made the node `z` for the header `x` on top of the branch
`rest`. The memory was `m` at the start and the best entry was `best`. The table has the array
for `n'` buckets at `c`, and the blocks `gone` were returned. -/
structure NewEntry (p : Permissions) (H : Heap (UserData p)) (M b : Word) (n : Nat) (ks : List Word)
    (name : Word → Hash256) (t : Shape) (key : Word → Word) (x : BlockHeader) (rest : Branch)
    (best : Word) (r : Nat → Word) (m : Memory) (z c : Word) (n' : Nat) (ks' : List Word)
    (gone : List (Word × Nat)) (out : Memory) : Prop where
  /-- Read-only bytes are the same. -/
  same : Frozen (user p) m out
  /-- The program may use the node. -/
  own : Owned (reads p) (writes p) 16 (z, 200)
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
  since : Since H gone (wroteParts M b n ks t r) (units (8 * (4 * ks.length + 32)) + 2) m out
  /-- The table has the block hash of the header. -/
  table : TableAt ((user p).sealed (entrySeal z)) H (M + 480#64) c n' ks'
    (Function.update name z x.hash) out
  /-- The new entry. -/
  entry : EntryAt ((user p).sealed (entrySeal z)) (z + 40#64) x rest out
  /-- The number of transactions in the block is not known. -/
  count : readLE out (z + 112#64) 4 = 0#64
  /-- Nor is the number of transactions up to the block. -/
  total : readLE out (z + 120#64) 8 = 0#64
  /-- The status is "valid tree". The block has no data and has not failed. -/
  status : readLE out (z + 128#64) 4 = 2#64
  /-- The best entry. -/
  slot : readLE out (r 2) 8 = nextBest m best (z + 40#64) (coreChainWork (x :: rest.headers))
  /-- The set of changed entries has the new entry. -/
  set : Joined (user p) H (M + 128#64) t key (z + 40#64) out

end BtcLean.Impl.ISA.X86.Chain
