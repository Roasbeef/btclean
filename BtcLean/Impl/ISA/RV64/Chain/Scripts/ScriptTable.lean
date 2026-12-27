import BtcLean.Impl.ISA.RV64.Chain.Connect.ScriptSite

/-!
# The table of the script cache

The script cache is a cuckoo table. Its entries are keys of 32 bytes. The object of the cache holds
a pointer to the entries, their number and a pointer to one bit for each entry. A set bit permits
a later insert to use the entry again.

Checked claims:

* `ScriptTable` states what a lookup reads and what it may write.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic

/-- The cache at `place` holds the entries `entries` at `table` and their bits at `marks`. -/
structure ScriptTable (p : Permissions) (r : Nat → Word) (place table marks : Word)
    (entries : List (List UInt8)) (m : Memory) : Prop where
  /-- The object can be read. -/
  object : Shown p.readable 8 (place, 144)
  /-- The pointer to the entries. -/
  start : readLE m (place + 104#64) 8 = table
  /-- The number of entries. -/
  size : readLE m (place + 128#64) 4 = BitVec.ofNat 64 entries.length
  /-- There is an entry. -/
  some : 0 < entries.length
  /-- The number fits in 32 bits. -/
  small : entries.length < 2 ^ 32
  /-- The entries can be read. -/
  rows : Shown p.readable 1 (table, 32 * entries.length)
  /-- An entry has 32 bytes. -/
  long : ∀ e ∈ entries, e.length = 32
  /-- The entries are in memory. -/
  text : ∀ i (lt : i < entries.length),
    Spells (table + BitVec.ofNat 64 (32 * i)) entries[i] m
  /-- The object is not on the stack of the function. -/
  apart : Apart (scriptStack r) (place, 144)
  /-- Neither are the entries. -/
  away : Apart (scriptStack r) (table, 32 * entries.length)
  /-- The pointer to the bits. -/
  flagged : readLE m (place + 136#64) 8 = marks
  /-- The bits can be read. -/
  bits : Span p.readable marks ((entries.length + 7) / 8)
  /-- The bits can be written. -/
  marked : Span p.writable marks ((entries.length + 7) / 8)
  /-- The bits are not on the stack of the function. -/
  off : Apart (scriptStack r) (marks, (entries.length + 7) / 8)
  /-- They are not in the object or in the entries. -/
  separate : Apart (marks, (entries.length + 7) / 8) (place, 144) ∧
    Apart (marks, (entries.length + 7) / 8) (table, 32 * entries.length)

end BtcLean.Impl.ISA.RV64.Chain
