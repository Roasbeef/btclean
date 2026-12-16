import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubDerCall

/-!
  # The reached RV64 lax DER parser entry

  The original checker holds the signature header above the
  verifier frame. Neither that header nor the externally allocated
  buffer can be part of the key parser's writable footprint.

  Checked claims:
  * Every successful SEC1 reply leads to the exact shortened signature.
  * The parsed public key remains in the verifier's first local object.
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

/-- The call to the lax parser retains the SEC1 result and supplies
the prefix of the actual signature up to its final method byte. -/
structure AtDer (encode : Point → Vector UInt8 64) (signature key : List UInt8)
    (v t w a : State) : Prop where
  /-- The exact key service call has returned to the verifier. -/
  reply : PublicReply encode t w
  /-- The call from the verifier is a finite checked path. -/
  path : CheckedTrace permissions w a
  /-- The PC and all three arguments identify the lax parser invocation. -/
  entry : DerEntry v.regs signature a
  /-- The key reply changed only private bytes below the verifier guard. -/
  scratch : PubScratch t.mem a.mem
  /-- The key object still contains the exact service result. -/
  point : ShaReply.argument a.mem pubObject 64 = keyOutput encode key
  /-- The complete signature prefix is passed to the lax parser. -/
  body : ShaReply.argument a.mem (a.regs 11) (a.regs 12) = signature.dropLast

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A successful parse of the original key reaches the signature parser
with the exact post-copy bytes on every admitted SEC1 return. -/
theorem AtPubParse.der (h : AtPubParse key s v t)
    (start : CheckerResumed hash signature key ptr address array r q digest s)
    (size : hash.length = 20) (bound : key.length ≤ 65) (limit : signature.length ≤ 520)
    (request : PublicRequest key t) (good : Spend.keyParses key = true)
    (reply : PublicReply encode t w) : ∃ a, AtDer encode signature key v t w a := by
  have post := request.answer bound reply
  have scratch := request.scratch reply
  have frame := h.writesBelow scratch
  have shorter := start.shorter
  rw [start.locals.2.1] at shorter
  have copy := frame.shorter limit shorter
  obtain ⟨mapped, ex, _⟩ := (frame.image start.memory.inputs.image).pubKey size
  obtain ⟨_, link, _, dst, _, _, held⟩ := h.entry
  obtain ⟨a, path, entry, mem⟩ := pubDerCall mapped ex (held.after post.kept)
    (by rw [post.result, keyCode, good]; rfl) copy
  rw [← post.link.trans link] at path
  refine ⟨a, reply, path, entry, mem.symm ▸ scratch, ?_, ?_⟩
  · rw [mem, ← dst]
    exact ShaReply.reads (by rw [post.object.1]; rfl)
      (by rw [post.object.1]; decide) post.object.2
  · obtain ⟨_, _, _, first, count, _⟩ := entry
    rw [mem, first]
    exact ShaReply.reads count (by rw [List.length_dropLast]; omega) copy.2

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
