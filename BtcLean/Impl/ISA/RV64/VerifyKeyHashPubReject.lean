import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubDerEmpty

/-!
  # RV64 parser failures at the checker continuation

  Use the same reply relation for all parsed inputs. A failed SEC1
  call returns directly. With a parsed key and an empty signature
  body the checked DER call also initializes the signature object.

  Checked claims:
  * Every admitted reply reaches a finite return with result zero.
  * Each admitted key representation has a concrete execution.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {ptr address array : Word}
  {hash signature key : List UInt8} {s t u v w : State} {digest : Hash256}

open BtcLean.Secp256k1
open Core.SecpParse (KeyResult keyResult keyCode keyOutput keyOutput_length ZeroResult zero)
open VerifySequenceFixture (readable writable executable)

variable {encode : Point → Vector UInt8 64} {output : List UInt8} {code : Nat}

open Core.SequencePool (signatureBuffer)
variable {a b c out : State}

/-- The checker reached the linked verifier and its public key parser.
Every response takes a checked return, directly or after the reached
DER initializer and each of its responses. -/
def RejectsParse (encode : Point → Vector UInt8 64) (signature key : List UInt8) (s : State) :
    Prop :=
  ∃ v t, AtPubParse key s v t ∧ PublicRequest key t ∧
    ∀ w, PublicReply encode t w →
      Returns permissions w (PubFailed s v) ∨
      ∃ a b, AtDer encode signature key v t w a ∧ AtCompact a b ∧
        ∀ c, CompactReply b c → Returns permissions c (PubFailed s v)

/-- A verifier rejection includes a key reply and a checked return.
The second branch also includes the exact DER and compact calls. -/
def ParseRejection (encode : Point → Vector UInt8 64) (signature key : List UInt8)
    (s v t out : State) : Prop :=
  AtPubParse key s v t ∧ PublicRequest key t ∧ PubFailed s v out ∧
    ∃ w, PublicReply encode t w ∧
      (Returns permissions w (· = out) ∨
        ∃ a b c, AtDer encode signature key v t w a ∧ AtCompact a b ∧ CompactReply b c ∧
          Returns permissions c (· = out))

/-- The two service replies can be instantiated on the same run,
giving a concrete checked return at the checker continuation. -/
theorem RejectsParse.witness (h : RejectsParse encode signature key s) (bound : key.length ≤ 65) :
    ∃ v t out, ParseRejection encode signature key s v t out := by
  obtain ⟨v, t, atKey, request, resume⟩ := h
  obtain ⟨w, pub⟩ := request.reply bound encode
  rcases resume w pub with direct | ⟨a, b, der, init, rest⟩
  · obtain ⟨before, out, path, ret, step, failed⟩ := direct
    exact ⟨v, t, out, atKey, request, failed, w, pub, .inl ⟨before, out, path, ret, step, rfl⟩⟩
  obtain ⟨c, post⟩ := compactReply init.request
  obtain ⟨before, out, path, ret, step, failed⟩ := rest c post
  exact ⟨v, t, out, atKey, request, failed, w, pub,
    .inr ⟨a, b, c, der, init, post, before, out, path, ret, step, rfl⟩⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- When a recognized key fails SEC1 parsing or the DER body is
empty, all verifier calls return zero after the hash return. -/
theorem CheckerResumed.rejectParse (start : CheckerResumed hash signature key ptr address array
    r q digest s) (encode : Point → Vector UInt8 64) (size : hash.length = 20)
    (shape : Spend.HasKeyShape key) (limit : signature.length ≤ 520)
    (bad : Spend.keyParses key = false ∨ signature.dropLast = []) :
    RejectsParse encode signature key s := by
  have bound : key.length ≤ 65 := by have := keyCopyLength shape; omega
  obtain ⟨v, t, h⟩ := start.parse size shape
  have image := start.memory.inputs.image
  have request := h.request image size bound
  refine ⟨v, t, h, request, ?_⟩
  intro w reply
  cases good : Spend.keyParses key with
  | false => exact .inl (h.badKey image size start.memory.inputs.guard request bound good reply)
  | true =>
    have empty := bad.resolve_left (by simp [good])
    obtain ⟨a, der⟩ := h.der start size bound limit request good reply
    obtain ⟨b, init⟩ := der.initialize start h size
    exact .inr ⟨a, b, der, init, fun _ => init.empty start h der size empty⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
