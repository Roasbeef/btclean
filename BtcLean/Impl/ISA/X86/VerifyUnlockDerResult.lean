import BtcLean.Impl.ISA.X86.VerifyUnlockDerReturn

/-!
  # The empty signature on both x86-64 parser branches

  The key response determines whether the verifier returns immediately
  or enters the DER routine. In the latter case every compact response
  returns to that routine's own zero-length test. The two paths both
  return zero to the checker.

  Checked claims:
  * Every admitted key reply has a checked failing continuation.
  * If DER is entered, the initializer admits a response and every
    response reaches both checked returns.
  * The expected signature test also rejects the same empty vector.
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

/-- The successful-key branch reaches the initializer. Each of its
replies leads through both the DER and public key verifier returns. -/
def EmptyDer (signature : List UInt8) (y b : State) : Prop :=
  ∃ e w, AtDerEntry signature y b e ∧ AtCompact e w ∧ (∃ q, CompactReply w q) ∧
    ∀ q, CompactReply w q → ∃ out, DerRejected y e q out ∧
      Returns permissions out (VerifyFailed y)

/-- A failed key takes the direct return. A parsed key forces the
second request and the original DER parser's empty-input check. -/
def EmptyVerified (encode : Point → Vector UInt8 64) (signature key : List UInt8)
    (y k : State) : Prop :=
  AtPublicParser key y k ∧ (∃ b, PublicReply encode k b) ∧
    ∀ b, PublicReply encode k b →
      (Spend.keyParses key = false ∧ Returns permissions b (VerifyFailed y)) ∨
      (Spend.keyParses key = true ∧ EmptyDer signature y b)

/-- The empty path reaches the proof's exact compact request and
every initialization response resumes both linked callers. -/
theorem LegacyHashReturn.emptyDer {epilogue : Option State}
    (h : LegacyHashReturn tx i coin hash signature key ptr address array method
      v u t d y epilogue)
    (size : hash.length = 20) (bound : signature.length ≤ 520)
    (empty : signature.dropLast = []) (parsed : Spend.keyParses key = true)
    (call : AtPublicParser key y k) (reply : PublicReply encode k b) :
    EmptyDer signature y b := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨e, entry⟩ := h.enterDer size bound parsed call reply
  obtain ⟨w, compact⟩ := entry.compact h.memory.source size
  refine ⟨e, w, entry, compact, compact.request.reply, ?_⟩
  intro q accepted
  obtain ⟨out, failed⟩ := compact.rejectEmpty entry h.memory.source size empty accepted
  exact ⟨out, failed, failed.failed h.memory.source size⟩

/-- After the legacy hash has returned, a method-only signature always
leads to the public key verifier's checked zero result. -/
theorem LegacyHashReturn.emptyVerified {epilogue : Option State}
    (h : LegacyHashReturn tx i coin hash signature key ptr address array method
      v u t d y epilogue)
    (size : hash.length = 20) (bound : signature.length ≤ 520)
    (shape : Spend.HasKeyShape key) (empty : signature.dropLast = [])
    (encode : Point → Vector UInt8 64) :
    ∃ k, EmptyVerified encode signature key y k := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨k, call⟩ := h.publicParser size shape
  refine ⟨k, call, call.request.reply encode, ?_⟩
  intro b reply
  cases ok : Spend.keyParses key with
  | false => exact .inl ⟨rfl, call.failed h.memory.source size reply ok⟩
  | true => exact .inr ⟨rfl, h.emptyDer size bound empty ok call reply⟩

/-- The independent functional check rejects the same empty signature
read at the actual post-hash pointer. -/
theorem LegacyHashReturn.emptyTest
    (h : LegacyHashReturn tx i coin hash signature key ptr address array method v u t d y)
    (empty : signature.dropLast = []) : returnedTest y = false := by
  rw [returnedTest, Core.Legacy.Readback.resultTest,
    Core.Legacy.Readback.readItem h.shorter (by rw [empty]; decide), empty]
  exact Spend.verifyEncoded_of_failed_parse (.inr (by decide))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
