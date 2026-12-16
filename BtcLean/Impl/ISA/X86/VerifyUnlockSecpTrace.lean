import BtcLean.Impl.ISA.X86.VerifyUnlockSecpReturn
import BtcLean.Impl.ISA.X86.VerifyUnlockDerTrace

/-!
  # Composing both signature services with the reached x86-64 DER return

  The continuation covers each DER result produced by the parser
  prefix. It includes a concrete reply at both subsequent service
  entries and a checked return for every admitted choice of replies.

  Checked claims:
  * The ECDSA return to the checker agrees with the legacy hash test.
  * The five service calls have a joint execution witness.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

variable {epilogue : Option State}

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse
open BtcLean.Secp256k1 (Point natOfBytes groupOrder)
open Core.SequencePool (payload)
open Eval.PubKey
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key left right : List UInt8} {m heap : Memory}
  {y k b e w q s t : State}
variable {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {u out z a c d : State} {code : Nat} {output : List UInt8}


variable {tx : Tx} {i : Nat} {coin : Coin} {ptr address array : Word}
  {method : UInt8} {v first entry choice : State}

/-- Each matching parser result continues through normalization
and verification. Both calls admit a response and all responses
lead to a finite verifier return with the indicated Boolean byte. -/
def AfterPair (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (key left right : List UInt8) (y : State) (ok : Bool) : Prop :=
  ∀ b e u out, ParsedDer sig left right y b e u out →
    KeyResult encode key 1 (ShaReply.argument out.mem verifySP 64) →
    ∃ s, NormalizeRequest y out s ∧ (∃ t, NormalizeReply sig s t) ∧
      ∀ t, NormalizeReply sig s t → Normalized sig y b out t ∧
      ∃ c, VerifyRequest y t c ∧ (∃ z, VerifyReply encode sig c z) ∧
        ∀ z, VerifyReply encode sig c z → Returns permissions z (VerifierResult y · ok)

/-- Every successful parser history reaches the two services and
returns the independently computed test of the original local operands. -/
theorem LegacyHashReturn.afterPair
    (h : LegacyHashReturn tx i coin hash signature key ptr address array method
      v first entry choice y epilogue)
    (rep : Faithful encode sig) (size : hash.length = 20)
    (shape : Spend.HasKeyShape key) (pair : Pair32 signature.dropLast left right) :
    AfterPair encode sig key left right y (returnedTest y) := by
  let _ := Core.Legacy.caller tx i coin
  intro b e u out parsed pub
  rw [parsed.publicKey] at pub
  obtain ⟨s, call⟩ := parsed.normalize h.memory.source size
  refine ⟨s, call, call.reply parsed pair, ?_⟩
  intro t reply
  have norm := call.resume parsed reply
  obtain ⟨c, verify⟩ := norm.verify h size
  exact ⟨norm, c, verify, verify.reply norm pub,
    fun _ response => verify.finish rep h size shape pair pub parsed norm response⟩

/-- One sequence of all five service replies ends at a single checker
state with the given byte in AL and the original frame restored. -/
def VerifiedTrace (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (signature key left right : List UInt8) (y k last : State) (ok : Bool) : Prop :=
  VerifierResult y last ok ∧
  ∃ b e w q s u out a t c z, AtPublicParser key y k ∧ PublicReply encode k b ∧
    AtDerEntry signature y b e ∧ AtCompact e w ∧ CompactReply w q ∧
    AtPair left right b e q s ∧ PairReply sig s u ∧ ParsedDer sig left right y b e u out ∧
    KeyResult encode key 1 (ShaReply.argument out.mem verifySP 64) ∧
    NormalizeRequest y out a ∧ NormalizeReply sig a t ∧ Normalized sig y b out t ∧
    VerifyRequest y t c ∧ VerifyReply encode sig c z ∧ Returns permissions z (· = last)

/-- The universal prefix and suffix claims have a joint witness with
the actual checker return state, including all intermediate calls. -/
theorem PairChecked.verified {ok : Bool}
    (h : PairChecked encode sig signature key left right y k)
    (suffix : AfterPair encode sig key left right y ok) :
    ∃ last, VerifiedTrace encode sig signature key left right y k last ok := by
  obtain ⟨b, e, w, q, s, u, out, sec, pub, der, init, zero, args, compact, parsed, obj⟩ :=
    h.witness
  obtain ⟨a, call, ⟨t, reply⟩, run⟩ := suffix b e u out parsed obj
  obtain ⟨norm, c, verify, ⟨z, response⟩, done⟩ := run t reply
  obtain ⟨before, last, ran, decode, step, result⟩ := done z response
  exact ⟨last, result, b, e, w, q, s, u, out, a, t, c, z, sec, pub, der, init, zero,
    args, compact, parsed, obj, call, reply, norm, verify, response,
    ⟨before, last, ran, decode, step, rfl⟩⟩

/-- The verifier's public result is the one in the witnessed return state. -/
theorem VerifiedTrace.result {ok : Bool}
    (h : VerifiedTrace encode sig signature key left right y k z ok) :
    VerifierResult y z ok := h.1

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
