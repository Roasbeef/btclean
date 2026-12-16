import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubVerifyReply

/-!
  # The RV64 linked verifier result

  Each scalar and point witness comes from the bytes read at
  its own call. Faithful representations force those arguments
  to agree with the key and DER body from the reached hash return.

  Checked claims:
  * Every verification reply selects the independent result on the actual hash.
  * The verifier returns that bit to the checker through the saved link.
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

open Core.SecpParse (Pair32 CompactResult compactCode compactOutput)
open VerifySequencePool (respond move)
open BtcLean.Impl.ISA.TokenizerImages

variable {left right body : List UInt8} {p z y x d e f g : State}

open Core.SecpParse (compactResult NormalizeResult VerifyResult Faithful)
variable {sig : Nat → Nat → Vector UInt8 64} {pairBytes normBytes keyBytes : List UInt8}

open Core.SecpParse (normalizeResult normalizeCode verifyCode verifyResult)
variable {j k l n o z' : State} {ok : Bool} {site link : Word} {image : Array (BitVec 8)}

open Core.Legacy.Readback (resultTest readLocalKey readItem)

/-- The code returned in x10 is precisely the independent result on
the original key, signature body and digest, for every admitted reply. -/
theorem VerifyRequest.verdict [supplied : Core.CallerMemory (BitVec 64)]
    (call : VerifyRequest v k l) (rep : Faithful encode sig)
    (start : CheckerResumed hash signature key ptr address array r q digest s)
    (h : AtPubParse key s v t) (shape : Spend.HasKeyShape key)
    (pair : Pair32 signature.dropLast left right)
    (parsed : ParsedDer encode sig key left right v t a g out)
    (norm : Normalized sig v t out k) (reply : VerifyReply encode sig l n) :
    n.regs 10 = if returnedTest s then 1 else 0 := by
  obtain ⟨point, x, y, code, verified, abi⟩ := reply
  obtain ⟨keyObj, sigObj, msg⟩ := call.inputs norm h
  rw [keyObj, sigObj, msg] at verified
  obtain ⟨_, _, _, low, _⟩ := norm.signature
  have result := rep.composed pair parsed.publicKey parsed.scalars low verified
  have fit : signature.dropLast.length < 2 ^ 64 := by
    rw [pair.2.2]
    simp [pair.1, pair.2.1]
  rw [abi.result, result, returnedTest, resultTest, start.locals.2.2.2.2,
    readLocalKey shape start.memory.bytes.contents, readItem start.shorter fit, start.result]
  split <;> rfl

/-- The verifier has actually returned to its checker with the expected bit. -/
structure VerifierResult (s v n o : State) (ok : Bool) : Prop where
  /-- The final path retires a checked return instruction. -/
  path : Returns permissions n (· = o)
  /-- The caller is at the instruction following the verifier call. -/
  pc : o.pc = coreRV64CheckECDSASignatureBase + 342
  /-- The result register encodes the Boolean. -/
  result : o.regs 10 = if ok then 1 else 0
  /-- The verifier's incoming nonvolatile registers and stack are restored. -/
  restored : GetOp.Restored v.regs o.regs
  /-- The checker's own frame and all external bytes are unchanged. -/
  frame : PubWrites s.mem o.mem

/-- The verified integer passes the Boolean conversion and guard,
then the actual return restores the checker at its saved link. -/
theorem VerifyRequest.finish [supplied : Core.CallerMemory (BitVec 64)]
    (call : VerifyRequest v k l) (rep : Faithful encode sig)
    (start : CheckerResumed hash signature key ptr address array r q digest s)
    (h : AtPubParse key s v t) (size : hash.length = 20) (shape : Spend.HasKeyShape key)
    (pair : Pair32 signature.dropLast left right)
    (parsed : ParsedDer encode sig key left right v t a g out)
    (norm : Normalized sig v t out k) (reply : VerifyReply encode sig l n) :
    ∃ o, VerifierResult s v n o (returnedTest s) := by
  have bit := call.verdict rep start h shape pair parsed norm reply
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

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
