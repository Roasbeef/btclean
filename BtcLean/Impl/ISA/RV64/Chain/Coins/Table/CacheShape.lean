import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointHash
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.Entry
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.PoolAt

/-!
# The parts of a coin cache

This module names everything that the memory of a coin cache consists of: the key of the hash
function, the array of the buckets, the entries in the order of their list, the ring of the
changed entries and the parts of the memory pool.

Checked claims:

* `CacheShape.bucket_lt`: the bucket of an outpoint is a bucket of the array.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The parts of a coin cache. -/
structure CacheShape where
  /-- The first word of the key of the hash function. -/
  k0 : Word
  /-- The second word of the key. -/
  k1 : Word
  /-- The array of the buckets. -/
  array : Word
  /-- The number of buckets. -/
  count : Nat
  /-- The entries in the order of their list. -/
  entries : List Entry
  /-- The changed entries. The address of a member is that of its outpoint. -/
  ring : List Word
  /-- Cells of the pool for entries that are not in the list yet. -/
  extra : List (Word × Nat)
  /-- The memory pool. -/
  pool : Word
  /-- The free cells of the pool. -/
  free : List (Word × Nat)
  /-- The unused end of the last chunk. -/
  rest : Word × Nat
  /-- The nodes of the list of chunks. -/
  links : List (Word × Nat)
  /-- The chunks. -/
  chunks : List (Word × Nat)

variable (s : CacheShape)

/-- The addresses of the nodes. -/
abbrev CacheShape.nodes : List Word := s.entries.map Entry.node

/-- The bucket of an outpoint. -/
def CacheShape.bucketOf (o : OutPoint) : Nat := (outPointHash s.k0 s.k1 o).toNat % s.count

/-- A small array is a cell of the pool. One bucket has its place in the cache object. -/
def CacheShape.small : List (Word × Nat) :=
  if 1 < s.count ∧ s.count ≤ 18 then [(s.array, 8 * s.count)] else []

/-- A large array is a block of its own. -/
def CacheShape.large : List (Word × Nat) :=
  if 18 < s.count then [(s.array, 8 * s.count)] else []

/-- The cells of the pool in use. -/
abbrev CacheShape.cells : List (Word × Nat) := s.small ++ (s.entries.map Entry.range ++ s.extra)

/-- The ranges of the cache with the object at `v`. The object of the pool is a part of the object
of the cache. -/
def CacheShape.ranges (v : Word) : List (Word × Nat) :=
  (v, 456) :: ((s.links ++ s.chunks) ++ (s.large ++ s.entries.flatMap Entry.blocks))

variable {s}

/-- The bucket is a bucket of the array. -/
theorem CacheShape.bucket_lt (some : 0 < s.count) (o : OutPoint) : s.bucketOf o < s.count :=
  Nat.mod_lt _ some

end BtcLean.Impl.ISA.RV64.Chain
