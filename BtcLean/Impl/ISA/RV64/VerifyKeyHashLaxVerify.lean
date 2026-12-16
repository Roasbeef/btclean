import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxParse
import BtcLean.Impl.ISA.RV64.VerifyKeyHashStrictVerify

/-!
  # Returning the lax ECDSA verdict on RV64

  Checked claims:
  * The checker observes the exact independent result on the original encoded signature.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open Tokenizer (word)
open BtcLean.Secp256k1
open Core.SequencePool (signatureBuffer)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m : Memory} {s t : State}
  {n i k : Nat} {xs ys : List UInt8} {tag : UInt8}

open Core.SecpParse (shortContent LaxFields compactField keptDigits Faithful)
open BtcLean.Impl.ISA.TokenizerImages
open Short (Args EmptySlot)
open Strict (Route Transfer)
variable
  {ptr address array : Word} {hash signature key left right : List UInt8} {digest : Hash256}
  {encode : Point → Vector UInt8 64} {a b c d e f g v w z : State} {pad skip : Nat}

variable {sig : Nat → Nat → Vector UInt8 64} {out j k l n o : State} {ok : Bool}

open Core.Legacy.Readback (resultTest readLocalKey readItem)

/-- The code returned in x10 is precisely the independent result on
the original key, signature body and digest, for every admitted reply. -/
theorem verdict [supplied : Core.CallerMemory (BitVec 64)]
    (call : VerifyRequest v k l) (rep : Faithful encode sig)
    (start : CheckerResumed hash signature key ptr address array r q digest s)
    (h : AtPubParse key s v t) (shape : Spend.HasKeyShape key)
    (limit : signature.length ≤ 520)
    (pair : LaxFields signature.dropLast left right pad skip)
    (parsed : ParsedDer encode sig key (compactField (keptDigits left right))
        (compactField (keptDigits right left)) v t a g out)
    (norm : Normalized sig v t out k) (reply : VerifyReply encode sig l n) :
    n.regs 10 = if returnedTest s then 1 else 0 := by
  obtain ⟨point, x, y, code, verified, abi⟩ := reply
  obtain ⟨keyObj, sigObj, msg⟩ := call.inputs norm h
  rw [keyObj, sigObj, msg] at verified
  obtain ⟨_, _, _, low, _⟩ := norm.signature
  have result := rep.composedLax pair parsed.publicKey parsed.scalars low verified
  have fit : signature.dropLast.length < 2 ^ 64 := by
    rw [List.length_dropLast]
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
    (limit : signature.length ≤ 520)
    (pair : LaxFields signature.dropLast left right pad skip)
    (parsed : ParsedDer encode sig key (compactField (keptDigits left right))
        (compactField (keptDigits right left)) v t a g out)
    (norm : Normalized sig v t out k) (reply : VerifyReply encode sig l n) :
    ∃ o, VerifierResult s v n o (returnedTest s) := by
  have bit := verdict call rep start h shape limit pair parsed norm reply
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

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax
