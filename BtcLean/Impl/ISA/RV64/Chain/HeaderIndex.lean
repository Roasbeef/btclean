import BtcLean.Impl.ISA.RV64.Chain.EntrySet.PointersAt
import BtcLean.Impl.ISA.RV64.Chain.IndexAdd.Site

/-!
  # The index of all headers in Core on RV64

  Core keeps one entry for each header in a hash table. An entry leads to the entry of the
  previous header, so the entries form a tree. The program also keeps the entry with the most
  work, the set of entries that have changed since the last write to disk, and the set of
  entries whose block failed.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The places of the index and its contents. A node of the table has the block hash at offset
8 and the entry at offset 40. -/
structure HeaderIndex where
  /-- The array of the hash table. -/
  array : Word
  /-- The number of buckets. -/
  buckets : Nat
  /-- The nodes of the table. -/
  nodes : List Word
  /-- The header in a node. -/
  head : Word → BlockHeader
  /-- The branch below the header in a node. -/
  below : Word → Branch
  /-- The entry with the most work. -/
  best : Word
  /-- The set of changed entries. -/
  changed : Shape
  /-- The entry in a node of this set. -/
  changedKey : Word → Word
  /-- The set of entries whose block failed. -/
  failed : Shape
  /-- The entry in a node of this set. -/
  failedKey : Word → Word

namespace HeaderIndex

/-- The block hash of the header in a node. -/
def name (I : HeaderIndex) (y : Word) : Hash256 := (I.head y).hash

/-- The branch that ends with the header in a node. -/
def branch (I : HeaderIndex) (y : Word) : Branch := (y + 40#64, I.head y) :: I.below y

/-- The index has the header with this hash. -/
def Has (I : HeaderIndex) (h : Hash256) : Prop := h ∈ I.nodes.map I.name

/-- The memory of the table and of the set of changed entries. The `ChainstateManager` is at
`c`. Its block manager starts at offset 2048. -/
def tables (I : HeaderIndex) (c : Word) : List (Word × Nat) :=
  indexParts (c + 2048#64) I.array I.buckets I.nodes I.changed

/-- The memory of the set of failed entries. -/
def failures (I : HeaderIndex) (c : Word) : List (Word × Nat) :=
  setParts (c + 3272#64) I.failed.list

/-- All memory of the index. -/
def parts (I : HeaderIndex) (c : Word) : List (Word × Nat) :=
  (c + 3312#64, 8) :: (I.tables c ++ I.failures c)

end HeaderIndex

end BtcLean.Impl.ISA.RV64.Chain
