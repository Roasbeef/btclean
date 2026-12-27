import BtcLean.Impl.ISA.X86.CacheVerifySchnorr

/-!
  # The caching Schnorr verifier as a contract on x86-64

  The contract describes the verifier for a caller that does not see the
  entries of the signature cache. The verifier returns the verdict of BIP340.
  The proof with the machine code of the cache is separate.

  Checked claims:
  * The registers and the memory at the call give the three operands.
  * Each call has an answer.
-/

namespace BtcLean.Impl.ISA.X86.CacheVerifySchnorr

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script (SignatureCache)
open BtcLean.Secp256k1 (Schnorr.verify)
open ShaReply (argument)

/-- The verdict on the signature that this call names. -/
def schnorrVerdict (t : State) : Bool :=
  Schnorr.verify (argument t.mem (t.regs 1) 32#64) (argument t.mem (t.regs 8) 32#64)
    (argument t.mem (t.regs 6) 64#64)

/-- The caching verifier for a caller that does not see the entries of the
cache at `place`. -/
def schnorrAnswers (p : Permissions) (place : Word) (cache : SignatureCache) : Library where
  ready t := ∃ sp this data pub hash digest key sig,
    Request p sp t (.salts place) cache this data pub hash digest key sig ∧
      Below p sp t.fsBase t.mem [] this data pub hash ∧ sig.length = 64
  reply t u := Answer (t.regs 4 - 104#64) t [] (schnorrVerdict t) u

/-- It is the verdict on the operands. -/
theorem Request.verdict {p : Permissions} {sp this data pub hash : Word} {t : State}
    {seat : Core.CacheSeat} {cache : SignatureCache} {digest key sig : List UInt8}
    (r : Request p sp t seat cache this data pub hash digest key sig)
    (size : sig.length = 64) : schnorrVerdict t = Schnorr.verify key digest sig := by
  have bytes := r.sigBytes
  rw [size] at bytes
  rw [schnorrVerdict, r.keyArg, r.sigArg, r.hashArg, r.keyBytes, r.hashBytes]
  exact congrArg _ bytes

/-- There is an answer to each call. -/
theorem schnorrAnswers_live (p : Permissions) (place : Word) (cache : SignatureCache)
    (t : State) : ∃ u, (schnorrAnswers p place cache).reply t u := by
  refine ⟨{
    pc := readLE t.mem (t.regs 4 - 104#64 + 104#64) 8
    regs := fun j => if j = 4 then t.regs 4 - 104#64 + 112#64
      else if j = 0 then (if schnorrVerdict t then 1 else 0)
      else if j = dfSlot then 0 else t.regs j
    flags := t.flags
    mem := t.mem
    fsBase := t.fsBase }, ⟨rfl, rfl, fun j mem => ?_, rfl, ?_⟩, ?_, .refl⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp [State.directionFlag, dfSlot]
  · change BitVec.truncate 8 (if schnorrVerdict t then 1#64 else 0#64) = _
    cases schnorrVerdict t <;> rfl

end BtcLean.Impl.ISA.X86.CacheVerifySchnorr
