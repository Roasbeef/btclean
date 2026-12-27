import BtcLean.Impl.ISA.X86.CacheVerifyRefers

/-!
  # The checker and its signature cache on x86-64

  The checker of the caching class refers to the signature cache of the node.

  Checked claims:
  * The checker and the cache survive writes to the stack block, and they
    serve a nested call.
-/

namespace BtcLean.Impl.ISA.X86.CacheVerify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script (SignatureCache)
open Core (CacheSeat)
open StackBlock (Away Nested Within spots)

/-- The checker and its cache, for a call that may use the stack block `z`. The
checker does not add entries to the cache, as in the validation of a block. The
stack guard is at `guard`. -/
structure Held (p : Permissions) (z : Word × Nat) (sp guard this : Word) (seat : CacheSeat)
    (cache : SignatureCache) (m : Memory) : Prop extends Refers p z sp guard this seat cache m where
  /-- It does not store new entries. -/
  store : readLE m (this + 40#64) 1 = 0
  /-- The cache holds its entries. -/
  stored : seat.Stored m
  /-- The entries lie outside the stack block. -/
  table : ∀ r ∈ seat.table, Away z sp r.1 r.2

variable {p : Permissions} {sp d guard this : Word} {m heap : Memory} {z y : Word × Nat}
  {seat : CacheSeat} {cache : SignatureCache} {os rs : List (Word × Nat)}

/-- The objects serve a nested call. -/
theorem Held.nested (h : Held p z sp guard this seat cache m) (fit : Nested z y d) :
    Held p y (sp + d) guard this seat cache m :=
  { h with
    toRefers := h.toRefers.nested fit
    table := fun r mem => (h.table r mem).nested fit }

/-- The objects survive writes that miss them. -/
theorem Held.changes (h : Held p z sp guard this seat cache m) (keep : Changes rs m heap)
    (object : Clear rs (this + 40#64) 16) (contexts : Clear rs seat.place 208)
    (table : ∀ r ∈ seat.table, Clear rs r.1 r.2) : Held p z sp guard this seat cache heap :=
  { h with
    toRefers := h.toRefers.changes keep object contexts
    store := by
      have clear := object.field 0 1 (by decide)
      rw [show this + 40#64 + BitVec.ofNat 64 0 = this + 40#64 from BitVec.add_zero _] at clear
      exact (keep.read clear).trans h.store
    stored := h.stored.after keep table }

/-- The objects survive the writes to the stack block. -/
theorem Held.after (h : Held p z sp guard this seat cache m) (keep : Changes (spots sp os) m heap)
    (fit : Within z os) : Held p z sp guard this seat cache heap :=
  h.changes keep (h.object.2.clear fit) (h.contexts.2.clear fit) fun r mem =>
    (h.table r mem).clear fit

end BtcLean.Impl.ISA.X86.CacheVerify
