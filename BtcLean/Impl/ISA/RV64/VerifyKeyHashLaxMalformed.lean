import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxReject
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubReject

/-!
  # Rejection after the measured RV64 DER call

  Checked claims:
  * Malformed DER gives a checked rejection for every service response and a concrete path.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open Tokenizer (word)
open BtcLean.Secp256k1
open Core.SequencePool (signatureBuffer)

set_option maxRecDepth 2048

variable {r q : Nat → Word} {m : Memory} {s t : State}
  {n i k : Nat} {xs ys : List UInt8} {tag : UInt8}

variable [supplied : Core.CallerMemory (BitVec 64)]
  {ptr address array : Word} {hash signature key : List UInt8} {digest : Hash256}
  {encode : Point → Vector UInt8 64} {a b c v w : State}

/-- A failed public key or malformed signature makes every admitted
response path return a false verifier result, whatever the digest. -/
theorem rejectParse (start : CheckerResumed hash signature key ptr address array r q digest s)
    (encode : Point → Vector UInt8 64) (size : hash.length = 20)
    (shape : Spend.HasKeyShape key) (limit : signature.length ≤ 520)
    (bad : Spend.keyParses key = false ∨ Der.parseLax signature.dropLast = none) :
    RejectsParse encode signature key s := by
  by_cases good : Spend.keyParses key = true
  · have invalid := bad.resolve_left (by simp [good])
    have bound : key.length ≤ 65 := by have := keyCopyLength shape; omega
    obtain ⟨v, t, h⟩ := start.parse size shape
    have request := h.request start.memory.inputs.image size bound
    refine ⟨v, t, h, request, ?_⟩
    intro w reply
    obtain ⟨a, der⟩ := h.der start size bound limit request good reply
    obtain ⟨b, init⟩ := der.initialize start h size
    exact .inr ⟨a, b, der, init, fun _ => rejected init start h der size limit invalid⟩
  exact start.rejectParse encode size shape limit (.inl (by simpa using good))

/-- The universal rejection is inhabited by a checked path carrying
the original key and shortened signature from the public-key verifier. -/
theorem existsRejected (start : CheckerResumed hash signature key ptr address array r q digest s)
    (encode : Point → Vector UInt8 64) (size : hash.length = 20)
    (shape : Spend.HasKeyShape key) (limit : signature.length ≤ 520)
    (bad : Spend.keyParses key = false ∨ Der.parseLax signature.dropLast = none) :
    ∃ v t out, ParseRejection encode signature key s v t out :=
  (rejectParse start encode size shape limit bad).witness (by
    have := keyCopyLength shape
    omega)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax
