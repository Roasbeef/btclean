import BtcLean.Impl.ISA.X86.VerifyUnlockLaxFailure
import BtcLean.Impl.ISA.X86.VerifyUnlockDerResult

/-!
  # Syntax failure after the x86-64 hash return

  EmptyVerified records the parser calls and checked false return.
  The same predicate covers every malformed signature.

  Checked claims:
  * All key and compact replies yield the original public-key verifier's
    zero result, with an actual reply available at each required call.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word Keeps)
open Core.SequencePool (payload headers Earlier)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u entry z request alloc setup stub back s t : State}

open Eval.LegacyHash (AtChoice destination)
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

variable {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin} {method : UInt8} {d : State}

open BtcLean.Secp256k1 (Point)
open BtcLean.Impl.ISA.Core.SecpParse
open Eval.PubKey

variable {y a b c k : State} {encode : Point → Vector UInt8 64}

variable {e q w out : State}

open BtcLean.Secp256k1.Der (parseLax)

/-- Successful key parsing and any admitted compact initialization
lead to the checked syntax failure and its verifier return. -/
theorem LegacyHashReturn.malformedDer {epilogue : Option State}
    (h : LegacyHashReturn tx i coin hash signature key ptr address array method
      v u t d y epilogue)
    (size : hash.length = 20) (bound : signature.length ≤ 520)
    (bad : parseLax signature.dropLast = none) (parsed : Spend.keyParses key = true)
    (call : AtPublicParser key y k) (reply : PublicReply encode k b) :
    EmptyDer signature y b := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨e, entry⟩ := h.enterDer size bound parsed call reply
  obtain ⟨w, compact⟩ := entry.compact h.memory.source size
  refine ⟨e, w, entry, compact, compact.request.reply, ?_⟩
  intro q accepted
  obtain ⟨out, failed⟩ := compact.rejectLax entry h.memory.source size bound bad accepted
  exact ⟨out, failed, failed.failed h.memory.source size⟩

/-- A malformed signature forces both outcomes of the key parser to
return zero to the caller under every permitted parser reply. -/
theorem LegacyHashReturn.malformedVerified {epilogue : Option State}
    (h : LegacyHashReturn tx i coin hash signature key ptr address array method
      v u t d y epilogue)
    (size : hash.length = 20) (bound : signature.length ≤ 520)
    (shape : Spend.HasKeyShape key) (bad : parseLax signature.dropLast = none)
    (encode : Point → Vector UInt8 64) :
    ∃ k, EmptyVerified encode signature key y k := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨k, call⟩ := h.publicParser size shape
  refine ⟨k, call, call.request.reply encode, ?_⟩
  intro b reply
  cases ok : Spend.keyParses key with
  | false => exact .inl ⟨rfl, call.failed h.memory.source size reply ok⟩
  | true => exact .inr ⟨rfl, h.malformedDer size bound bad ok call reply⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
