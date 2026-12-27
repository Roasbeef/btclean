import BtcLean.Impl.ISA.Core.ShaCopy
import BtcLean.Impl.ISA.HeapPrivate
import BtcLean.Impl.ISA.X86.CacheCode
import BtcLean.Impl.ISA.X86.CacheVerifyRefers
import BtcLean.Impl.ISA.X86.CoreTaprootMoves

/-!
  # The checker of a caller and the salts of its cache on x86-64

  The outermost caller owns the checker and the salted contexts of the
  signature cache. The verifiers may write the lock of the cache and its
  table. No caller relies on these bytes.

  Checked claims:
  * The checker and the salts are the same at each later point.
  * They meet the conditions of the two verifiers.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script (SignatureCache)
open Core (CacheSeat CacheSalted)
open CoreTaproot (Caller Caller.apart Caller.later Caller.owned)

/-- A checker at `this` that refers to the cache at `seat`. -/
structure CacheRefers (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory)
    (this : Word) (seat : CacheSeat) (cache : SignatureCache) : Prop where
  /-- The code is mapped. -/
  linked : ∀ k : CacheCode, Mapped k.base k.code base ∧ UserSpan p.executable k.base k.code.size
  /-- The two fields that the class adds are a caller range. -/
  object : Caller p H S base (this + 40#64) 16
  /-- It refers to the cache. -/
  place : readLE base (this + 48#64) 8 = seat.place
  /-- The two salted contexts are a caller range. -/
  contexts : Caller p H S base seat.place 208
  /-- They have absorbed the salts. -/
  salted : CacheSalted base seat.place cache
  /-- The ranges that a verifier may change are writable. -/
  idle : ∀ r ∈ seat.idle, UserSpan p.writable r.1 r.2
  /-- No caller relies on them. -/
  hidden : H.Private seat.idle

variable {p : Permissions} {H : Heap (Data p)} {S T z : Word × Nat} {base m : Memory}
  {this guard sp a : Word} {seat : CacheSeat} {cache : SignatureCache}
  {mine : List (Word × Nat)} {k n : Nat}

/-- The hidden ranges miss what the caller owns. -/
theorem CacheRefers.miss (h : CacheRefers p H S base this seat cache) (own : H.Owned m a n) :
    Clear seat.idle a n := fun _ mem => (h.hidden.apart (r := (a, n)) own mem).reads

/-- The salted contexts after a move. -/
private theorem salted {ok ok' : Word → Prop} {y : Word × Nat} {t : Word}
    (h : CacheSalted base seat.place cache) (go : Core.Moves ok z sp base ok' y t m)
    (own : StackBlock.Foreign ok z sp seat.place 208) : CacheSalted m seat.place cache :=
  ⟨h.ecdsa.moved (go.argument (own.head 104 (by decide))),
    h.schnorr.moved (go.argument (own.field 104 104 (by decide)))⟩

/-- The checker at a later point of the caller. -/
theorem CacheRefers.later (h : CacheRefers p H S base this seat cache)
    (write : UserSpan p.writable S.1 S.2) (work : HeapWork H S base m mine k) (part : Part T S) :
    CacheRefers p H T m this seat cache := by
  have go := Caller.later (p := p) work part
  exact { h with
    linked := fun k => CoreTaproot.codeLater write work (h.linked k)
    object := go.range _ _ h.object
    place := by
      have := go.read (h.object.field 8 8 (by decide))
      rw [BitVec.add_assoc] at this
      exact this.trans h.place
    contexts := go.range _ _ h.contexts
    salted := CheckSig.salted h.salted go h.contexts }

/-- The checker meets the conditions of its verifiers at each point where the
stack block of the call lies on the shared stack. -/
theorem CacheRefers.point (h : CacheRefers p H S base this seat cache)
    (work : HeapWork H S base m mine k) (part : Part (sp + z.1, z.2) S)
    (own : H.Owned base guard 8) : CacheVerify.Refers p z sp guard this seat cache m := by
  have go := CoreTaproot.moves (p := p) work part
  exact {
    object := go.range _ _ h.object
    place := by
      have := go.read (h.object.field 8 8 (by decide))
      rw [BitVec.add_assoc] at this
      exact this.trans h.place
    contexts := go.range _ _ h.contexts
    salted := CheckSig.salted h.salted go h.contexts
    idle := fun r mem => ⟨h.idle r mem, by
      have own : H.Owned m S.1 S.2 := work.owned ⟨S, List.mem_cons_self, .refl⟩
      exact ((h.hidden.apart (r := S) own mem).symm.mono part).reads⟩
    idleGuard := h.miss own
    idleObject := h.miss (Caller.owned h.object) }

end BtcLean.Impl.ISA.X86.CheckSig
