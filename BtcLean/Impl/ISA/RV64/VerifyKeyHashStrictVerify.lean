import BtcLean.Impl.ISA.RV64.VerifyKeyHashStrictParse
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubVerifyTrace

/-!
  # RV64 checks the retained pair against the original message

  The verifier reads the key, normalized signature and digest
  from the measured call. The independent ECDSA check uses the
  original DER, including any out-of-range INTEGER.

  Checked claims:
  * The checked return reports the independent Boolean for every strict pair.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Strict

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}

open BtcLean.Secp256k1
open Core.SequencePool (signatureBuffer)
open Core.SecpParse (ShortPair shortContent shortBody compactField shortByte)
open VerifySequencePool (respond move)
open BtcLean.Impl.ISA.TokenizerImages

variable {ptr address array : Word} {hash signature key : List UInt8} {digest : Hash256}
  {encode : Point → Vector UInt8 64} {a b c d e f g : State} {left right body : List UInt8}
  {pad skip : Nat}

open Core.SecpParse (StrictFields StrictPart keptDigits)
open Short (Args Moved EmptySlot Cursor site payload nonzeroHead)

open Core.SecpParse (Pair32 Faithful keyCode compactField_value)
variable {sig : Nat → Nat → Vector UInt8 64} {out j k l n o : State} {ok : Bool}

open Core.Legacy.Readback (resultTest readLocalKey readItem)

/-- The code returned in x10 is precisely the independent result on
the original key, signature body and digest, for every admitted reply. -/
theorem verdict [supplied : Core.CallerMemory (BitVec 64)]
    (call : VerifyRequest v k l) (rep : Faithful encode sig)
    (start : CheckerResumed hash signature key ptr address array r q digest s)
    (h : AtPubParse key s v t) (shape : Spend.HasKeyShape key)
    (pair : StrictFields signature.dropLast left right pad skip)
    (parsed : ParsedDer encode sig key (compactField (keptDigits left right))
        (compactField (keptDigits right left)) v t a g out)
    (norm : Normalized sig v t out k) (reply : VerifyReply encode sig l n) :
    n.regs 10 = if returnedTest s then 1 else 0 := by
  obtain ⟨point, x, y, code, verified, abi⟩ := reply
  obtain ⟨keyObj, sigObj, msg⟩ := call.inputs norm h
  rw [keyObj, sigObj, msg] at verified
  obtain ⟨_, _, _, low, _⟩ := norm.signature
  have result := rep.composedStrict pair parsed.publicKey parsed.scalars low verified
  have fit : signature.dropLast.length < 2 ^ 64 := by
    rw [pair.length]
    have := pair.fit
    omega
  rw [abi.result, result, returnedTest, resultTest, start.locals.2.2.2.2,
    readLocalKey shape start.memory.bytes.contents, readItem start.shorter fit, start.result]
  split <;> rfl

/-- The verified integer passes the Boolean conversion and guard,
then the actual return restores the checker at its saved link. -/
theorem finish [supplied : Core.CallerMemory (BitVec 64)]
    (call : VerifyRequest v k l) (rep : Faithful encode sig)
    (start : CheckerResumed hash signature key ptr address array r q digest s)
    (h : AtPubParse key s v t) (size : hash.length = 20) (shape : Spend.HasKeyShape key)
    (pair : StrictFields signature.dropLast left right pad skip)
    (parsed : ParsedDer encode sig key (compactField (keptDigits left right))
        (compactField (keptDigits right left)) v t a g out)
    (norm : Normalized sig v t out k) (reply : VerifyReply encode sig l n) :
    ∃ o, VerifierResult s v n o (returnedTest s) := by
  have bit := verdict call rep start h shape pair parsed norm reply
  obtain ⟨pc, live, scratch⟩ := call.resume norm reply
  have frame := h.writesBelow scratch
  have saved : PubSaved v.regs t.mem := by rw [h.writes]; exact pubSave_words _ _
  obtain ⟨mapped, ex, _⟩ := (frame.image start.memory.inputs.image).pubKey size
  obtain ⟨before, z, path, ret, step, loc, keep, value, same⟩ :=
    pubVerified mapped ex live (scratch.saved saved) h.top (by rw [h.link]; decide)
      (frame.guard start.memory.inputs.guard) (returnedTest s) bit
  rw [← pc] at path
  exact ⟨z, ⟨before, z, path, ret, step, rfl⟩, loc.trans h.link, value, keep,
    same.symm ▸ frame⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Strict
