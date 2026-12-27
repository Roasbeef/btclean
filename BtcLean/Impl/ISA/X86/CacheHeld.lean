import BtcLean.Impl.ISA.Core.ShaCopy
import BtcLean.Impl.ISA.HeapPrivate
import BtcLean.Impl.ISA.X86.CacheCode
import BtcLean.Impl.ISA.X86.CacheGet
import BtcLean.Impl.ISA.X86.CacheVerifyStack
import BtcLean.Impl.ISA.X86.CoreTaprootMoves
import BtcLean.Impl.ISA.LibraryCovers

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
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script (SignatureCache)
open Core (CacheSeat CacheSalted)
open CoreTaproot (Caller Caller.apart Caller.later Caller.owned)

/-- A checker at `this` with the cache at `seat`. It adds no entries to the
cache, as in the validation of a block. -/
structure CacheHeld (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base : Memory) (this : Word) (seat : CacheSeat) (cache : SignatureCache) : Prop where
  /-- The code is mapped. -/
  linked : ∀ k : CacheCode, Mapped k.base k.code base ∧ UserSpan p.executable k.base k.code.size
  /-- The library includes the functions that hash. -/
  sha : lib.Covers (CoreSha.library p)
  /-- It includes the lookup in this cache. -/
  lookup : lib.Covers (CacheGet.library p seat cache.known)
  /-- The two fields that the class adds are a caller range. -/
  object : Caller p H S base (this + 40#64) 16
  /-- It does not store new entries. -/
  store : readLE base (this + 40#64) 1 = 0
  /-- It refers to the cache. -/
  place : readLE base (this + 48#64) 8 = seat.place
  /-- The two salted contexts are a caller range. -/
  contexts : Caller p H S base seat.place 208
  /-- They have absorbed the salts. -/
  salted : CacheSalted base seat.place cache
  /-- The cache holds its entries. -/
  stored : seat.Stored base
  /-- The entries are caller ranges. -/
  table : ∀ r ∈ seat.table, Caller p H S base r.1 r.2
  /-- The lock and the marks are writable. -/
  idle : ∀ r ∈ seat.idle, UserSpan p.writable r.1 r.2
  /-- No caller relies on them. -/
  hidden : H.Private seat.idle

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S T z : Word × Nat}
  {base m : Memory} {this guard sp a : Word} {seat : CacheSeat} {cache : SignatureCache}
  {mine : List (Word × Nat)} {k n : Nat}

/-- The marks miss what the caller owns. -/
theorem CacheHeld.miss (h : CacheHeld p H lib S base this seat cache) (own : H.Owned m a n) :
    Clear seat.idle a n := fun _ mem => (h.hidden.apart (r := (a, n)) own mem).reads

/-- The salted contexts after a move. -/
private theorem salted {ok ok' : Word → Prop} {y : Word × Nat} {t : Word}
    (h : CacheSalted base seat.place cache) (go : Core.Moves ok z sp base ok' y t m)
    (own : StackBlock.Foreign ok z sp seat.place 208) : CacheSalted m seat.place cache :=
  ⟨h.ecdsa.moved (go.argument (own.head 104 (by decide))),
    h.schnorr.moved (go.argument (own.field 104 104 (by decide)))⟩

/-- The caching checker at a later point of the caller. -/
theorem CacheHeld.later (h : CacheHeld p H lib S base this seat cache)
    (write : UserSpan p.writable S.1 S.2) (work : HeapWork H S base m mine k) (part : Part T S) :
    CacheHeld p H lib T m this seat cache := by
  have go := Caller.later (p := p) work part
  exact { h with
    linked := fun k => CoreTaproot.codeLater write work (h.linked k)
    object := go.range _ _ h.object
    store := (go.read (h.object.head 1 (by decide))).trans h.store
    place := by
      have := go.read (h.object.field 8 8 (by decide))
      rw [BitVec.add_assoc] at this
      exact this.trans h.place
    contexts := go.range _ _ h.contexts
    salted := CheckSig.salted h.salted go h.contexts
    stored := fun r mem i lt => (go.at_ (h.table r mem) lt).trans (h.stored r mem i lt)
    table := fun r mem => go.range _ _ (h.table r mem) }

/-- The checker meets the conditions of its verifiers at each point where the
stack block of the call lies on the shared stack. -/
theorem CacheHeld.point (h : CacheHeld p H lib S base this seat cache)
    (work : HeapWork H S base m mine k) (part : Part (sp + z.1, z.2) S)
    (own : H.Owned base guard 8) : CacheVerify.Held p z sp guard this seat cache m := by
  have go := CoreTaproot.moves (p := p) work part
  exact {
    object := go.range _ _ h.object
    store := (go.read (h.object.head 1 (by decide))).trans h.store
    place := by
      have := go.read (h.object.field 8 8 (by decide))
      rw [BitVec.add_assoc] at this
      exact this.trans h.place
    contexts := go.range _ _ h.contexts
    salted := CheckSig.salted h.salted go h.contexts
    stored := fun r mem i lt => (go.at_ (h.table r mem) lt).trans (h.stored r mem i lt)
    table := fun r mem => (go.range _ _ (h.table r mem)).2
    idle := fun r mem => ⟨h.idle r mem, by
      have own : H.Owned m S.1 S.2 := work.owned ⟨S, List.mem_cons_self, .refl⟩
      exact ((h.hidden.apart (r := S) own mem).symm.mono part).reads⟩
    idleGuard := h.miss own
    idleObject := h.miss (Caller.owned h.object) }

end BtcLean.Impl.ISA.X86.CheckSig
