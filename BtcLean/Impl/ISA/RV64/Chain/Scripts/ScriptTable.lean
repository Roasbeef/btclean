import BtcLean.Impl.ISA.RV64.Chain.Connect.ScriptSite

/-!
# The table of the script cache

The script cache is a cuckoo table. Its entries are keys of 32 bytes. The object of the cache holds
a pointer to the entries and their number.

Checked claims:

* `ScriptTable` states what a lookup reads.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic

/-- The cache at `place` holds the entries `entries` at `table`. -/
structure ScriptTable (p : Permissions) (r : Nat → Word) (place table : Word)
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

end BtcLean.Impl.ISA.RV64.Chain
