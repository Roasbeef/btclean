import BtcLean.Impl.ISA.Ranges

/-!
  # The table of Core's signature cache in memory

  A SignatureCache object holds two salted SHA-256 contexts, a cuckoo table and
  a lock. The table has one array of 32-byte entries, one mark for each entry
  that says whether the entry may be replaced, and one bit for each entry that
  tells its age. The object holds the addresses of these three arrays.

  Checked claims:
  * The ranges that a lookup or a new entry may change are named here. The
    proofs of the machine code use these names.
-/

namespace BtcLean.Impl.ISA.Core

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- Where a signature cache and its table live. -/
structure CacheTable where
  /-- The address of the SignatureCache object. -/
  place : Word := 0
  /-- The address of the first entry. -/
  slots : Word := 0
  /-- The address of the marks. -/
  marks : Word := 0
  /-- The address of the bits that tell the age of the entries. -/
  epochs : Word := 0
  /-- The number of entries. -/
  size : Nat := 0
  /-- The greatest number of moves for one new entry. -/
  depth : Word := 0

namespace CacheTable

/-- The table and the lock in the object. -/
abbrev object (T : CacheTable) : Word × Nat := (T.place + 208#64, 152)

/-- The lock in the object. -/
abbrev lock (T : CacheTable) : Word × Nat := (T.place + 304#64, 56)

/-- The counter of new entries in the object. -/
abbrev counter (T : CacheTable) : Word × Nat := (T.place + 288#64, 4)

/-- The array of entries. -/
abbrev slotRange (T : CacheTable) : Word × Nat := (T.slots, 32 * T.size)

/-- The array of marks. -/
abbrev markRange (T : CacheTable) : Word × Nat := (T.marks, (T.size + 7) / 8)

/-- The array of ages. -/
abbrev epochRange (T : CacheTable) : Word × Nat := (T.epochs, 8 * ((T.size + 63) / 64))

/-- The four ranges of memory that the table uses. -/
abbrev regions (T : CacheTable) : List (Word × Nat) :=
  [T.object, T.slotRange, T.markRange, T.epochRange]

/-- The ranges that a lookup may change. -/
abbrev quiet (T : CacheTable) : List (Word × Nat) := [T.lock, T.markRange]

/-- The ranges that a new entry may change. -/
abbrev moving (T : CacheTable) : List (Word × Nat) :=
  [T.counter, T.lock, T.slotRange, T.markRange, T.epochRange]

/-- The address of an entry. -/
abbrev slot (T : CacheTable) (i : Nat) : Word := T.slots + word (32 * i)

end CacheTable

end BtcLean.Impl.ISA.Core
