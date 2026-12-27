import BtcLean.Impl.ISA.LibraryCovers
import BtcLean.Impl.ISA.X86.CacheGet
import BtcLean.Impl.ISA.X86.CacheRefers
import BtcLean.Impl.ISA.X86.CacheVerifyHeld

/-!
  # The caching checker of a caller on x86-64

  The outermost caller owns the checker and the signature cache. A lookup may
  write the lock of the cache and the marks of its entries. No caller relies
  on these bytes.

  Checked claims:
  * The checker and its cache are the same at each later point.
  * They meet the conditions of the two verifiers.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script (SignatureCache)
open Core (CacheSeat)
open CoreTaproot (Caller Caller.later)

/-- A checker at `this` with the cache at `seat`. It adds no entries to the
cache, as in the validation of a block. -/
structure CacheHeld (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base : Memory) (this : Word) (seat : CacheSeat) (cache : SignatureCache) : Prop
    extends CacheRefers p H S base this seat cache where
  /-- The library includes the functions that hash. -/
  sha : lib.Covers (CoreSha.library p)
  /-- It includes the lookup in this cache. -/
  lookup : lib.Covers (CacheGet.library p seat cache.known)
  /-- It does not store new entries. -/
  store : readLE base (this + 40#64) 1 = 0
  /-- The cache holds its entries. -/
  stored : seat.Stored base
  /-- The entries are caller ranges. -/
  table : ∀ r ∈ seat.table, Caller p H S base r.1 r.2

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S T z : Word × Nat}
  {base m : Memory} {this guard sp : Word} {seat : CacheSeat} {cache : SignatureCache}
  {mine : List (Word × Nat)} {k : Nat}

/-- The caching checker at a later point of the caller. -/
theorem CacheHeld.later (h : CacheHeld p H lib S base this seat cache)
    (write : UserSpan p.writable S.1 S.2) (work : HeapWork H S base m mine k) (part : Part T S) :
    CacheHeld p H lib T m this seat cache := by
  have go := Caller.later (p := p) work part
  exact { h with
    toCacheRefers := h.toCacheRefers.later write work part
    store := (go.read (h.object.head 1 (by decide))).trans h.store
    stored := fun r mem i lt => (go.at_ (h.table r mem) lt).trans (h.stored r mem i lt)
    table := fun r mem => go.range _ _ (h.table r mem) }

/-- The checker meets the conditions of its verifiers at each point where the
stack block of the call lies on the shared stack. -/
theorem CacheHeld.point (h : CacheHeld p H lib S base this seat cache)
    (work : HeapWork H S base m mine k) (part : Part (sp + z.1, z.2) S)
    (own : H.Owned base guard 8) : CacheVerify.Held p z sp guard this seat cache m := by
  have go := CoreTaproot.moves (p := p) work part
  exact { h.toCacheRefers.point work part own with
    store := (go.read (h.object.head 1 (by decide))).trans h.store
    stored := fun r mem i lt => (go.at_ (h.table r mem) lt).trans (h.stored r mem i lt)
    table := fun r mem => (go.range _ _ (h.table r mem)).2 }

end BtcLean.Impl.ISA.X86.CheckSig
