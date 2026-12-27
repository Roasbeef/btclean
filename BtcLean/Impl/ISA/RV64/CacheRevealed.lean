import BtcLean.Impl.ISA.Core.CacheTableSeat
import BtcLean.Impl.ISA.RV64.CacheInstalled
import BtcLean.Impl.ISA.RV64.CacheVerifyEcdsaRequest
import BtcLean.Impl.ISA.RV64.CacheVerifySchnorrRequest

/-!
  # A call of a caching verifier with the table in view on RV64

  The caller meets the conditions of a verifier without the table. In the
  whole memory the verifier has the same operands, and it may change the
  table.

  Checked claims:
  * `Installed.ecdsa`, `Installed.schnorr`: the call meets the conditions of
    the verifier that runs the code of the cache.
-/

namespace BtcLean.Impl.ISA.RV64.CacheTables

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SignatureCache)
open CacheVerify (Refers Stack Texts block)
open Core (CacheImports CacheTable)
open Hasher (Routine)
open StackBlock (Foreign)

variable {q p : Permissions} {T : CacheTable} {I : CacheImports} {m blank : Memory}
  {sp cell this vec data pub hash : Word} {z : Word × Nat} {cache : SignatureCache} {s : State}
  {digest key sig : List UInt8} {R E : Routine}

/-- The ranges that a new entry changes miss what the caller reads. -/
theorem Installed.still {a : Word} {n : Nat} (h : Installed q p T I m)
    (read : Span q.readable a n) : Clear T.moving a n := fun r mem i lt =>
  CacheTable.moving_hidden (fun s own => h.clear read s own i lt) r mem

/-- The checker and the salts. -/
theorem Installed.refers (h : Installed q p T I m)
    (r : Refers q z sp cell this (.salts T.place) cache (hide T.regions blank m))
    (write : Span q.writable (sp + z.1) z.2) (guard : Span q.readable cell 8) :
    Refers p z sp cell this T.seat cache m where
  object := h.area r.object
  even := r.even
  place := by
    have := r.object.1.field 8 8 (by decide)
    rw [BitVec.add_assoc] at this
    exact (h.load this).symm.trans r.place
  contexts := h.area r.contexts
  round := r.round
  salted := r.salted.after (rs := T.regions) (fun x out => (hide_changes x out).symm)
    (h.clear r.contexts.1)
  idle := fun w mem => by
    obtain ⟨s, own, part⟩ := CacheTable.moving_part w mem
    exact ⟨h.writes w mem, ((Apart.of_reads (r := s) (h.stack write s own)).mono_right part).reads⟩
  idleGuard := h.still guard
  idleObject := h.still r.object.1

/-- The code of a verifier. -/
theorem Installed.texts (h : Installed q p T I m) (t : Texts R E q (hide T.regions blank m)) :
    Texts R E p m :=
  ⟨h.text t.verifier, h.text t.entry, fun k => h.text (t.services k), h.text t.lookup⟩

/-- The stack of a verifier. -/
theorem Installed.room (h : Installed q p T I m) (s : Stack q sp) : Stack p sp :=
  ⟨s.aligned, s.read.mono h.within.2.1, s.write.mono h.within.2.2⟩

/-- A call of the ECDSA verifier. -/
theorem Installed.ecdsa (h : Installed q p T I s.mem)
    (r : CacheVerifyEcdsa.Request q sp cell (hidden T.regions blank s) (.salts T.place) cache this
      vec data pub hash digest key sig) :
    CacheVerifyEcdsa.Request p sp cell s T.seat cache this vec data pub hash digest key sig := {
  pc := r.pc
  top := r.top
  texts := h.texts r.texts
  stack := h.room r.stack
  link := r.link
  thisArg := r.thisArg
  vecArg := r.vecArg
  keyArg := r.keyArg
  hashArg := r.hashArg
  got := h.area r.got
  gotEntry := (h.load r.got.1).symm.trans r.gotEntry
  guard := h.area r.guard
  round := r.round
  held := h.refers r.held r.stack.write r.guard.1
  hashArea := h.area r.hashArea
  hashBytes := (h.slice (len := 32#64) r.hashArea.1).symm.trans r.hashBytes
  vecArea := h.area r.vecArea
  vecEven := r.vecEven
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
    (r : CacheVerifySchnorr.Request q sp cell (hidden T.regions blank s) (.salts T.place) cache
      this data pub hash digest key sig) :
    CacheVerifySchnorr.Request p sp cell s T.seat cache this data pub hash digest key sig := {
  pc := r.pc
  top := r.top
  texts := h.texts r.texts
  stack := h.room r.stack
  link := r.link
  thisArg := r.thisArg
  sigArg := r.sigArg
  lenArg := r.lenArg
  keyArg := r.keyArg
  hashArg := r.hashArg
  got := h.area r.got
  gotEntry := (h.load r.got.1).symm.trans r.gotEntry
  guard := h.area r.guard
  round := r.round
  held := h.refers r.held r.stack.write r.guard.1
  hashArea := h.area r.hashArea
  hashBytes := (h.slice (len := 32#64) r.hashArea.1).symm.trans r.hashBytes
  short := r.short
  sigArea := h.area r.sigArea
  sigBytes := (h.slice (by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := r.short; omega)]
    exact r.sigArea.1)).symm.trans r.sigBytes
  keyArea := h.area r.keyArea
  keyBytes := (h.slice (len := 32#64) r.keyArea.1).symm.trans r.keyBytes }

end BtcLean.Impl.ISA.RV64.CacheTables
