import BtcLean.Impl.ISA.Core.CacheSalted

/-!
  # Core's signature cache in memory

  A SignatureCache object has its entries, a lock and one mark for each entry
  behind the two salted contexts.

  Checked claim:
  * The entries survive writes that miss them.
-/

namespace BtcLean.Impl.ISA.Core

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- Where a signature cache lives. -/
structure CacheSeat where
  /-- The address of the object. -/
  place : Word := 0
  /-- The ranges that decide which entries a lookup finds. A lookup does not
  change them. -/
  table : List (Word × Nat) := []
  /-- The bytes of these ranges. -/
  image : Word → BitVec 8 := fun _ => 0
  /-- The ranges that a lookup may change. They hold the lock and the marks
  of the entries. -/
  idle : List (Word × Nat) := []

/-- The cache of an object at `place` whose entries and lock are out of sight. -/
abbrev CacheSeat.salts (place : Word) : CacheSeat where
  place := place

/-- The memory holds the entries. -/
def CacheSeat.Stored (seat : CacheSeat) (m : Memory) : Prop :=
  ∀ r ∈ seat.table, ∀ i < r.2, m (r.1 + word i) = seat.image (r.1 + word i)

variable {seat : CacheSeat} {m heap : Memory} {rs : List (Word × Nat)}

/-- The entries survive writes that miss them. -/
theorem CacheSeat.Stored.after (h : seat.Stored m) (keep : Changes rs m heap)
    (gap : ∀ r ∈ seat.table, Clear rs r.1 r.2) : seat.Stored heap := fun r mem i lt =>
  (keep _ fun q own => gap r mem q own i lt).trans (h r mem i lt)

end BtcLean.Impl.ISA.Core
