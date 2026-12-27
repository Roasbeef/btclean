import BtcLean.Impl.ISA.Core.CacheSeat
import BtcLean.Impl.ISA.RV64.HasherEnv
import BtcLean.Impl.ISA.Ranges
import BtcLean.Impl.ISA.StackNested

/-!
  # The checker and its signature cache on RV64

  The checker of the caching class refers to the signature cache of the node.

  Checked claim:
  * The checker and the cache survive writes to the stack block, and they
    serve a nested call.
-/

namespace BtcLean.Impl.ISA.RV64.CacheVerify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Script (SignatureCache)
open Core (CacheSeat CacheSalted)
open StackBlock (Away Foreign Nested Within spots)

/-- The checker and its cache, for a call that may use the stack block `z`. The
checker does not add entries to the cache, as in the validation of a block. -/
structure Held (p : Permissions) (z : Word × Nat) (sp cell this : Word) (seat : CacheSeat)
    (cache : SignatureCache) (m : Memory) : Prop where
  /-- The two fields that the class adds are a caller range. -/
  object : Foreign p.readable z sp (this + 40#64) 16
  /-- The checker is aligned. -/
  even : this.toNat % 8 = 0
  /-- It does not store new entries. -/
  store : readLE m (this + 40#64) 1 = 0
  /-- It refers to the cache. -/
  place : readLE m (this + 48#64) 8 = seat.place
  /-- The two salted contexts are a caller range. -/
  contexts : Foreign p.readable z sp seat.place 208
  /-- They are aligned. -/
  round : seat.place.toNat % 8 = 0
  /-- They have absorbed the salts. -/
  salted : CacheSalted m seat.place cache
  /-- The cache holds its entries. -/
  stored : seat.Stored m
  /-- The entries lie outside the stack block. -/
  table : ∀ r ∈ seat.table, Away z sp r.1 r.2
  /-- The ranges that a lookup may change are writable and lie outside the
  stack block. -/
  idle : ∀ r ∈ seat.idle, Span p.writable r.1 r.2 ∧ Away z sp r.1 r.2
  /-- They miss the stack guard. -/
  idleGuard : Clear seat.idle cell 8
  /-- They miss the checker. -/
  idleObject : Clear seat.idle (this + 40#64) 16

variable {p : Permissions} {sp d cell this : Word} {m heap : Memory} {z y : Word × Nat}
  {seat : CacheSeat} {cache : SignatureCache} {os rs : List (Word × Nat)}

/-- The marks of the cache miss each range of the block. -/
theorem Held.idleSlot (h : Held p z sp cell this seat cache m) (o : Word) (n : Nat)
    (fit : Within z [(o, n)]) : Clear seat.idle (sp + o) n := fun q mem =>
  ((h.idle q mem).2.clear fit (sp + o, n) (by simp [spots])).flip

/-- The marks are writable. -/
theorem Held.idleOwn (h : Held p z sp cell this seat cache m) :
    ∀ q ∈ seat.idle, Span p.writable q.1 q.2 := fun q mem => (h.idle q mem).1

/-- The objects serve a nested call. -/
theorem Held.nested (h : Held p z sp cell this seat cache m) (fit : Nested z y d) :
    Held p y (sp + d) cell this seat cache m :=
  { h with
    object := h.object.nested fit
    contexts := h.contexts.nested fit
    table := fun r mem => (h.table r mem).nested fit
    idle := fun r mem => ⟨(h.idle r mem).1, (h.idle r mem).2.nested fit⟩ }

/-- The objects survive writes that miss them. -/
theorem Held.changes (h : Held p z sp cell this seat cache m) (keep : Changes rs m heap)
    (object : Clear rs (this + 40#64) 16) (contexts : Clear rs seat.place 208)
    (table : ∀ r ∈ seat.table, Clear rs r.1 r.2) : Held p z sp cell this seat cache heap := by
  have field (o k : Nat) (fits : o + k ≤ 16) := keep.read (object.field o k fits)
  exact { h with
    store := by simpa using (field 0 1 (by decide)).trans (by simpa using h.store)
    place := by
      have := field 8 8 (by decide)
      rw [BitVec.add_assoc] at this
      exact this.trans h.place
    salted := h.salted.after keep contexts
    stored := h.stored.after keep table }

/-- The objects survive the writes to the stack block. -/
theorem Held.after (h : Held p z sp cell this seat cache m) (keep : Changes (spots sp os) m heap)
    (fit : Within z os) : Held p z sp cell this seat cache heap :=
  h.changes keep (h.object.2.clear fit) (h.contexts.2.clear fit) fun r mem =>
    (h.table r mem).clear fit

end BtcLean.Impl.ISA.RV64.CacheVerify
