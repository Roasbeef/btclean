import BtcLean.Impl.ISA.Core.ShaCopy
import BtcLean.Impl.ISA.HeapPrivate
import BtcLean.Impl.ISA.RV64.CacheCode
import BtcLean.Impl.ISA.RV64.CacheGet
import BtcLean.Impl.ISA.RV64.CacheVerifyStack
import BtcLean.Impl.ISA.RV64.CoreTaprootMoves
import BtcLean.Impl.ISA.LibraryCovers

/-!
  # The caching checker of a caller on RV64

  The outermost caller owns the checker and the signature cache. A lookup may
  write the lock of the cache and the marks of its entries. No caller relies
  on these bytes.

  Checked claims:
  * The checker and its cache are the same at each later point.
  * They meet the conditions of the two verifiers.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Script (SignatureCache)
open Core (CacheSeat CacheSalted)

/-- A checker at `this` with the cache at `seat`. It adds no entries to the
cache, as in the validation of a block. -/
structure CacheHeld (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base : Memory) (this : Word) (seat : CacheSeat) (cache : SignatureCache) : Prop where
  /-- The code is mapped. -/
  linked : ∀ k : CacheCode, Mapped k.base k.code base ∧ TextAccess p k.base k.code.size
  /-- The library includes the functions that hash. -/
  sha : lib.Covers (CoreSha.library p)
  /-- It includes the lookup in this cache. -/
  lookup : lib.Covers (CacheGet.library p seat cache.known)
  /-- The two fields that the class adds are a caller range. -/
  object : HeldRange p H S base (this + 40#64) 16
  /-- The checker is aligned. -/
  even : this.toNat % 8 = 0
  /-- It does not store new entries. -/
  store : readLE base (this + 40#64) 1 = 0
  /-- It refers to the cache. -/
  place : readLE base (this + 48#64) 8 = seat.place
  /-- The two salted contexts are a caller range. -/
  contexts : HeldRange p H S base seat.place 208
  /-- They are aligned. -/
  round : seat.place.toNat % 8 = 0
  /-- They have absorbed the salts. -/
  salted : CacheSalted base seat.place cache
  /-- The cache holds its entries. -/
  stored : seat.Stored base
  /-- The entries are caller ranges. -/
  table : ∀ r ∈ seat.table, HeldRange p H S base r.1 r.2
  /-- The lock and the marks are writable. -/
  idle : ∀ r ∈ seat.idle, Span p.writable r.1 r.2
  /-- No caller relies on them. -/
  hidden : H.Private seat.idle

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S T z : Word × Nat}
  {base m : Memory} {this cell sp a : Word} {seat : CacheSeat} {cache : SignatureCache}
  {mine : List (Word × Nat)} {k n : Nat}

/-- What an outer caller owns is unchanged. -/
theorem HeldRange.later (work : HeapWork H S base m mine k) (part : Part T S) :
    Core.Moves (Held p H base) (0#64, S.2) S.1 base (Held p H m) (0#64, T.2) T.1 m := by
  refine ⟨fun a n own => ⟨⟨own.1.1, fun i lt => ⟨(own.1.2 i lt).1, work.old (own.1.2 i lt).2⟩⟩, ?_⟩,
    fun a own => ?_⟩
  · have := ((CoreTaproot.HeldRange.apart own).mono part).reads
    change StackBlock.Away (0#64, T.2) T.1 a n
    unfold StackBlock.Away
    rwa [BitVec.add_zero]
  · have taken : H.Owned base a 1 := fun i lt => (own.1.2 i lt).2
    simpa using work.keeps.byte taken (Clear.single (CoreTaproot.HeldRange.apart own).reads)
      (Nat.lt_succ_self 0)

/-- The caller owns such a range. -/
theorem HeldRange.owned (h : HeldRange p H S base a n) : H.Owned base a n :=
  fun i lt => (h.1.2 i lt).2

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
    (write : Span p.writable S.1 S.2) (work : HeapWork H S base m mine k) (part : Part T S) :
    CacheHeld p H lib T m this seat cache := by
  have go := HeldRange.later (p := p) work part
  exact { h with
    linked := fun k => CoreTaproot.codeLater write work (h.linked k)
    object := go.range _ _ h.object
    store := (go.read (h.object.head 1 (by decide))).trans h.store
    place := by
      have := go.read (h.object.field 8 8 (by decide))
      rw [BitVec.add_assoc] at this
      exact this.trans h.place
    contexts := go.range _ _ h.contexts
    salted := CoreSpend.salted h.salted go h.contexts
    stored := fun r mem i lt => (go.at_ (h.table r mem) lt).trans (h.stored r mem i lt)
    table := fun r mem => go.range _ _ (h.table r mem) }

/-- The checker meets the conditions of its verifiers at each point where the
stack block of the call lies on the shared stack. -/
theorem CacheHeld.point (h : CacheHeld p H lib S base this seat cache)
    (work : HeapWork H S base m mine k) (part : Part (sp + z.1, z.2) S)
    (guard : H.Owned base cell 8) : CacheVerify.Held p z sp cell this seat cache m := by
  have go := CoreTaproot.moves (p := p) work part
  exact {
    object := go.range _ _ h.object
    even := h.even
    store := (go.read (h.object.head 1 (by decide))).trans h.store
    place := by
      have := go.read (h.object.field 8 8 (by decide))
      rw [BitVec.add_assoc] at this
      exact this.trans h.place
    contexts := go.range _ _ h.contexts
    round := h.round
    salted := CoreSpend.salted h.salted go h.contexts
    stored := fun r mem i lt => (go.at_ (h.table r mem) lt).trans (h.stored r mem i lt)
    table := fun r mem => (go.range _ _ (h.table r mem)).2
    idle := fun r mem => ⟨h.idle r mem, by
      have own : H.Owned m S.1 S.2 := work.owned ⟨S, List.mem_cons_self, .refl⟩
      exact ((h.hidden.apart (r := S) own mem).symm.mono part).reads⟩
    idleGuard := h.miss guard
    idleObject := h.miss (HeldRange.owned h.object) }

end BtcLean.Impl.ISA.RV64.CoreSpend
