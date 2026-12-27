import BtcLean.Impl.ISA.Core.CacheTableSeat
import BtcLean.Impl.ISA.X86.CacheInstalled
import BtcLean.Impl.ISA.X86.CacheVerifyEcdsaRequest
import BtcLean.Impl.ISA.X86.CacheVerifySchnorrRequest

/-!
  # A call of a caching verifier with the table in view on x86-64

  The caller meets the conditions of a verifier without the table. In the
  whole memory the verifier has the same operands, and it may change the
  table.

  Checked claims:
  * `Installed.ecdsa`, `Installed.schnorr`: the call meets the conditions of
    the verifier that runs the code of the cache.
-/

namespace BtcLean.Impl.ISA.X86.CacheTables

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SignatureCache)
open CacheVerify (Refers Texts)
open Core (CacheImports CacheTable)
open Hasher (Routine user)
open StackBlock (Foreign)

set_option maxRecDepth 65536

variable {q p : Permissions} {T : CacheTable} {I : CacheImports} {m blank : Memory}
  {sp guard this vec data pub hash : Word} {z : Word × Nat} {cache : SignatureCache} {s : State}
  {digest key sig : List UInt8} {R E : Routine}

/-- The ranges that a new entry changes miss what the caller reads. -/
theorem Installed.still {a : Word} {n : Nat} (h : Installed q p T I m)
    (read : UserSpan q.readable a n) : Clear T.moving a n := fun r mem i lt =>
  CacheTable.moving_hidden (fun s own => h.clear read s own i lt) r mem

/-- The checker and the salts. -/
theorem Installed.refers (h : Installed q p T I m)
    (r : Refers q z sp guard this (.salts T.place) cache (hide T.regions blank m))
    (read : UserSpan q.readable (sp + z.1) z.2) (cell : UserSpan q.readable guard 8) :
    Refers p z sp guard this T.seat cache m where
  object := h.area r.object
  place := by
    have := r.object.1.field 8 8 (by decide)
    rw [BitVec.add_assoc] at this
    exact (h.load this).symm.trans r.place
  contexts := h.area r.contexts
  salted := r.salted.after (rs := T.regions) (fun x out => (hide_changes x out).symm)
    (h.clear r.contexts.1)
  idle := fun w mem => by
    obtain ⟨s, own, part⟩ := CacheTable.moving_part w mem
    exact ⟨h.writes w mem, ((Apart.of_reads (r := s) (h.stack read s own)).mono_right part).reads⟩
  idleGuard := h.still cell
  idleObject := h.still r.object.1

/-- The code of a verifier. -/
theorem Installed.texts (h : Installed q p T I m) (t : Texts R E q (hide T.regions blank m)) :
    Texts R E p m :=
  ⟨h.text t.verifier, h.text t.entry, fun k => h.text (t.services k), h.text t.lookup⟩

/-- The stack of a verifier. -/
theorem Installed.room {depth size above : Nat} (h : Installed q p T I m)
    (s : StackRoom q depth size above sp) : StackRoom p depth size above sp :=
  ⟨s.aligned, s.read.mono h.within.2.1, s.write.mono h.within.2.2⟩

/-- The block of a verifier with its return link. -/
theorem block_read {n : Nat} (room : StackRoom q 4264 n 8 sp) :
    UserSpan q.readable (sp + (CacheVerify.block n).1) (CacheVerify.block n).2 := by
  have := room.read
  rwa [BitVec.sub_eq_add_neg,
    show -BitVec.ofNat 64 4264 = 18446744073709547352#64 by decide] at this

/-- A call of the ECDSA verifier. -/
theorem Installed.ecdsa (h : Installed q p T I s.mem)
    (r : CacheVerifyEcdsa.Request q sp (hidden T.regions blank s) (.salts T.place) cache this
      vec data pub hash digest key sig) :
    CacheVerifyEcdsa.Request p sp s T.seat cache this vec data pub hash digest key sig := {
  pc := r.pc
  top := r.top
  direction := r.direction
  texts := h.texts r.texts
  room := h.room r.room
  link := by
    have := r.link
    rwa [show readLE (hidden T.regions blank s).mem (sp + 88#64) 8 = readLE s.mem (sp + 88#64) 8
      from h.load (r.room.load 88#64 8 (by decide))] at this
  thisArg := r.thisArg
  vecArg := r.vecArg
  keyArg := r.keyArg
  hashArg := r.hashArg
  guard := h.area r.guard
  held := h.refers r.held (block_read r.room) r.guard.1
  hashArea := h.area r.hashArea
  hashBytes := (h.slice (len := 32#64) r.hashArea.1).symm.trans r.hashBytes
  vecArea := h.area r.vecArea
  first := (h.load ((r.vecArea.head 8 (by decide)).1)).symm.trans r.first
  last := (h.load (r.vecArea.field 8 8 (by decide)).1).symm.trans r.last
  short := r.short
  sigArea := h.area r.sigArea
  sigBytes := (h.slice (by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := r.short; omega)]
    exact r.sigArea.1)).symm.trans r.sigBytes
  valid := r.valid
  keyArea := h.area r.keyArea
  keyBytes := (h.slice (by
    rw [word, BitVec.toNat_ofNat]
    exact (r.keyArea.head _ (Nat.mod_le _ _)).1)).symm.trans r.keyBytes }

/-- A call of the Schnorr verifier. -/
theorem Installed.schnorr (h : Installed q p T I s.mem)
    (r : CacheVerifySchnorr.Request q sp (hidden T.regions blank s) (.salts T.place) cache
      this data pub hash digest key sig) :
    CacheVerifySchnorr.Request p sp s T.seat cache this data pub hash digest key sig := {
  pc := r.pc
  top := r.top
  direction := r.direction
  texts := h.texts r.texts
  room := h.room r.room
  link := by
    have := r.link
    rwa [show readLE (hidden T.regions blank s).mem (sp + 104#64) 8 = readLE s.mem (sp + 104#64) 8
      from h.load (r.room.load 104#64 8 (by decide))] at this
  thisArg := r.thisArg
  sigArg := r.sigArg
  lenArg := r.lenArg
  keyArg := r.keyArg
  hashArg := r.hashArg
  guard := h.area r.guard
  held := h.refers r.held (block_read r.room) r.guard.1
  hashArea := h.area r.hashArea
  hashBytes := (h.slice (len := 32#64) r.hashArea.1).symm.trans r.hashBytes
  short := r.short
  sigArea := h.area r.sigArea
  sigBytes := (h.slice (by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := r.short; omega)]
    exact r.sigArea.1)).symm.trans r.sigBytes
  keyArea := h.area r.keyArea
  keyBytes := (h.slice (len := 32#64) r.keyArea.1).symm.trans r.keyBytes }

end BtcLean.Impl.ISA.X86.CacheTables
