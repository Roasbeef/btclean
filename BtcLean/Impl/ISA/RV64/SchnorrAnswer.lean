import BtcLean.Impl.ISA.RV64.CacheVerifySchnorr

/-!
  # The caching Schnorr verifier as a contract on RV64

  The contract describes the verifier for a caller that does not see the
  entries of the signature cache. The verifier returns the verdict of BIP340.
  The proof with the machine code of the cache is separate.

  Checked claims:
  * The registers and the memory at the call give the three operands.
  * Each call has an answer.
-/

namespace BtcLean.Impl.ISA.RV64.CacheVerifySchnorr

open BtcLean.Impl.Btcd.RiscV (Word State put)
open BtcLean.Script (SignatureCache)
open BtcLean.Secp256k1 (Schnorr.verify)
open ShaReply (argument)

/-- The verdict on the signature that this call names. -/
def schnorrVerdict (t : State) : Bool :=
  Schnorr.verify (argument t.mem (t.regs 13) 32#64) (argument t.mem (t.regs 14) 32#64)
    (argument t.mem (t.regs 11) 64#64)

/-- The caching verifier for a caller that does not see the entries of the
cache at `place`. -/
def schnorrAnswers (p : Permissions) (place : Word) (cache : SignatureCache) : Library where
  ready t := ∃ sp cell this data pub hash digest key sig,
    Request p sp cell t (.salts place) cache this data pub hash digest key sig ∧
      Below p sp cell t.mem [] this data pub hash ∧ sig.length = 64
  reply t u := Answer (t.regs 2 - 112#64) t [] (schnorrVerdict t) u

/-- It is the verdict on the operands. -/
theorem Request.verdict {p : Permissions} {sp cell this data pub hash : Word} {t : State}
    {seat : Core.CacheSeat} {cache : SignatureCache} {digest key sig : List UInt8}
    (r : Request p sp cell t seat cache this data pub hash digest key sig)
    (size : sig.length = 64) : schnorrVerdict t = Schnorr.verify key digest sig := by
  have bytes := r.sigBytes
  rw [size] at bytes
  rw [schnorrVerdict, r.keyArg, r.sigArg, r.hashArg, r.keyBytes, r.hashBytes]
  exact congrArg _ bytes

/-- There is an answer to each call. -/
theorem schnorrAnswers_live (p : Permissions) (place : Word) (cache : SignatureCache)
    (t : State) : ∃ u, (schnorrAnswers p place cache).reply t u :=
  ⟨⟨t.regs 1, put t.regs 10 (if schnorrVerdict t then 1 else 0), t.mem⟩, ⟨rfl, by
    rw [BitVec.sub_add_cancel]; rfl, fun j mem => by
    have : j ≠ 10 := by rintro rfl; exact absurd mem (by decide)
    simp [put, this]⟩, by simp [put], .refl⟩

end BtcLean.Impl.ISA.RV64.CacheVerifySchnorr
