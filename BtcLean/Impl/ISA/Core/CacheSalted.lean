import BtcLean.Impl.ISA.Changes
import BtcLean.Impl.ISA.Core.ShaChanges
import BtcLean.Script.Spend.SignatureCache

/-!
  # The salted contexts of Core's signature cache

  A SignatureCache object starts with two SHA-256 contexts. Each one has
  absorbed the nonce and the byte that stands for one kind of signature.

  Checked claims:
  * The input of an entry starts with the salt of its kind.
  * The contexts survive writes that miss them.
-/

namespace BtcLean.Impl.ISA.Core

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Script (SignatureCache)
open Core.Sha (Buffered)

/-- The bytes that come first in the input of every entry of one kind. -/
def cacheSalt (cache : SignatureCache) (kind : UInt8) : List UInt8 :=
  cache.nonce.toList ++ kind :: List.replicate 31 0

/-- The input of an entry starts with the salt. -/
theorem cacheSalt_input (cache : SignatureCache) (kind : UInt8) (sighash key sig : List UInt8) :
    cache.input kind sighash key sig = cacheSalt cache kind ++ sighash ++ key ++ sig := rfl

/-- The salt has 64 bytes. -/
theorem cacheSalt_length (cache : SignatureCache) (kind : UInt8) :
    (cacheSalt cache kind).length = 64 := by
  simp [cacheSalt]

/-- The two salted contexts. -/
structure CacheSalted (m : Memory) (place : Word) (cache : SignatureCache) : Prop where
  /-- The context for ECDSA signatures. -/
  ecdsa : Buffered m place (cacheSalt cache 0x45)
  /-- The context for Schnorr signatures. -/
  schnorr : Buffered m (place + 104#64) (cacheSalt cache 0x53)

variable {m heap : Memory} {place : Word} {cache : SignatureCache} {rs : List (Word × Nat)}

/-- The contexts survive writes that miss them. -/
theorem CacheSalted.after (h : CacheSalted m place cache) (keep : Changes rs m heap)
    (gap : Clear rs place 208) : CacheSalted heap place cache := by
  have first : Clear rs place 104 := by simpa using gap.field 0 104 (by decide)
  exact ⟨h.ecdsa.changes keep first, h.schnorr.changes keep (gap.field 104 104 (by decide))⟩

end BtcLean.Impl.ISA.Core
