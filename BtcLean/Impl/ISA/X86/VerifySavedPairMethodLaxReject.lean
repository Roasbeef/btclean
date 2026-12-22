import BtcLean.Impl.ISA.X86.VerifySavedPairMethodKeyRequest
import BtcLean.Impl.ISA.X86.VerifyUnlockLaxParsed
import BtcLean.Impl.ISA.X86.VerifyUnlockDerReach

/-!
  # Parser rejection on the flagged key request

  A failed key parse returns immediately. A parsed key enters the
  linked DER routine and the real initializer before a syntax error.

  Checked claims:
  * Every selected request in either failure path has a reply.
  * All replies lead to a checked false return to the original verifier caller.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core.SecpParse
open BtcLean.Secp256k1
open Core.Legacy (image)
open Eval.PubKey

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address : Word} {method : UInt8}
  {flags : Script.Flags} {origin target u t d r y a s b e q out z k : State}
  {tx : Tx} {i : Nat} {coin : Coin}
  {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {left right : List UInt8} {padL padR : Nat}

/-- Failure of the SEC1 or lax signature parser reaches the
actual zero return through the selected key request. -/
theorem MethodDigest.rejectParse
    (h : MethodDigest flags tx i coin hash signature key ptr address method
      origin target u t d r y)
    (request : MethodKeyRequest flags tx i hash signature key method origin y k)
    (size : hash.length = 20) (limit : signature.length ≤ 520)
    (bad : Spend.keyParses key = false ∨ Der.parseLax signature.dropLast = none)
    (encode : Point → Vector UInt8 64) :
    EmptyVerified encode signature key y k := by
  let _supplied : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  obtain ⟨available, all⟩ := request.replies encode
  refine ⟨request.call, available, ?_⟩
  intro b reply
  have next := (all b reply).next
  cases parsed : Spend.keyParses key
  · rw [parsed, ite_eq_right (by decide)] at next
    obtain ⟨_, z, ⟨before, _, trace, decode, step, rfl⟩, failed, _⟩ := next
    exact .inl ⟨rfl, before, _, trace, decode, step, failed⟩
  rw [ite_eq_left parsed] at next
  obtain ⟨e, entry, _⟩ := next
  have malformed := bad.resolve_left (by rw [parsed]; decide)
  obtain ⟨w, compact⟩ := entry.compact h.memory.source size
  refine .inr ⟨rfl, e, w, entry, compact, compact.request.reply, ?_⟩
  intro q accepted
  obtain ⟨out, failed⟩ := compact.rejectLax entry h.memory.source size limit malformed accepted
  exact ⟨out, failed, failed.failed h.memory.source size⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
