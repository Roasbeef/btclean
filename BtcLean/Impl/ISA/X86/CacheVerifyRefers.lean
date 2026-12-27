import BtcLean.Impl.ISA.Core.CacheLocs
import BtcLean.Impl.ISA.Core.CacheSeat
import BtcLean.Impl.ISA.Ranges
import BtcLean.Impl.ISA.StackNested
import BtcLean.Impl.ISA.X86.HasherEnv

/-!
  # A checker that refers to a signature cache on x86-64

  The class with a signature cache adds two fields to the checker. The first
  one says whether the checker stores new entries. The second one is the
  address of the cache, which starts with two salted SHA-256 contexts.

  Checked claim:
  * The checker and the contexts survive writes that miss them, and they serve
    a nested call.
-/

namespace BtcLean.Impl.ISA.X86.CacheVerify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script (SignatureCache)
open Core (CacheSeat CacheSalted)
open Hasher (user)
open StackBlock (Away Foreign Nested Within spots)

/-- The checker and the salts of its cache, for a call that may use the stack
block `z`. The call may change the ranges in `seat.idle`. The stack guard is at
`guard`. -/
structure Refers (p : Permissions) (z : Word × Nat) (sp guard this : Word) (seat : CacheSeat)
    (cache : SignatureCache) (m : Memory) : Prop where
  /-- The two fields that the class adds are a caller range. -/
  object : Foreign (user p) z sp (this + 40#64) 16
  /-- It refers to the cache. -/
  place : readLE m (this + 48#64) 8 = seat.place
  /-- The two salted contexts are a caller range. -/
  contexts : Foreign (user p) z sp seat.place 208
  /-- They have absorbed the salts. -/
  salted : CacheSalted m seat.place cache
  /-- The ranges that may change are writable and lie outside the stack
  block. -/
  idle : ∀ r ∈ seat.idle, UserSpan p.writable r.1 r.2 ∧ Away z sp r.1 r.2
  /-- They miss the stack guard. -/
  idleGuard : Clear seat.idle guard 8
  /-- They miss the checker. -/
  idleObject : Clear seat.idle (this + 40#64) 16

variable {p : Permissions} {sp d guard this : Word} {m heap : Memory} {z y : Word × Nat}
  {seat : CacheSeat} {cache : SignatureCache} {os rs : List (Word × Nat)}

/-- The verifiers invert the permission to store entries in a 32-bit register and
take its low byte. -/
theorem erase_flag (m : Memory) (a : Word) :
    (((readLE m a 1 ^^^ 1#64).truncate 32).zeroExtend 64 |>.truncate (8 * 1)).zeroExtend 64 =
      readLE m a 1 ^^^ 1#64 := by
  have byte : readLE m a 1 < 256#64 := Core.read_byte m a
  generalize readLE m a 1 = v at byte ⊢
  bv_decide

/-- They compare that byte with zero before they store an entry. -/
theorem store_flag (m : Memory) (a : Word) (store : readLE m a 1 ≠ 0) :
    (readLE m a 1 <<< 56 == (0#8).zeroExtend 64 <<< 56) = false := by
  have byte : readLE m a 1 < 256#64 := Core.read_byte m a
  replace store : readLE m a 1 ≠ 0#64 := store
  generalize readLE m a 1 = v at byte store ⊢
  bv_decide

/-- These ranges miss each range of the block. -/
theorem Refers.idleSlot (h : Refers p z sp guard this seat cache m) (o : Word) (n : Nat)
    (fit : Within z [(o, n)]) : Clear seat.idle (sp + o) n := fun q mem =>
  ((h.idle q mem).2.clear fit (sp + o, n) (by simp [spots])).flip

/-- They are writable. -/
theorem Refers.idleOwn (h : Refers p z sp guard this seat cache m) :
    ∀ q ∈ seat.idle, UserSpan p.writable q.1 q.2 := fun q mem => (h.idle q mem).1

/-- The objects serve a nested call. -/
theorem Refers.nested (h : Refers p z sp guard this seat cache m) (fit : Nested z y d) :
    Refers p y (sp + d) guard this seat cache m :=
  { h with
    object := h.object.nested fit
    contexts := h.contexts.nested fit
    idle := fun r mem => ⟨(h.idle r mem).1, (h.idle r mem).2.nested fit⟩ }

/-- The objects survive writes that miss them. -/
theorem Refers.changes (h : Refers p z sp guard this seat cache m) (keep : Changes rs m heap)
    (object : Clear rs (this + 40#64) 16) (contexts : Clear rs seat.place 208) :
    Refers p z sp guard this seat cache heap :=
  { h with
    place := by
      have := keep.read (object.field 8 8 (by decide))
      rw [BitVec.add_assoc] at this
      exact this.trans h.place
    salted := h.salted.after keep contexts }

/-- The objects survive the writes to the stack block. -/
theorem Refers.after (h : Refers p z sp guard this seat cache m)
    (keep : Changes (spots sp os) m heap) (fit : Within z os) :
    Refers p z sp guard this seat cache heap :=
  h.changes keep (h.object.2.clear fit) (h.contexts.2.clear fit)

end BtcLean.Impl.ISA.X86.CacheVerify
