import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubNormalize

/-!
  # The RV64 normalized signature in memory

  Normalization may clobber volatile registers, scratch below the
  verifier and the original signature object. The key remains live
  and the saved operands select the next call.

  Checked claims:
  * Every allowed response preserves the key and installs the represented low-S pair.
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

/-- The normalized object and key are ready at the next context load. -/
structure Normalized (sig : Nat → Nat → Vector UInt8 64) (v t out k : State) : Prop where
  /-- The saved link resumes at the second context load. -/
  pc : k.pc = coreRV64PubKeyVerifyBase + 154
  /-- The saved operands still select the two objects and original digest. -/
  held : DerHeld v.regs k.regs
  /-- The key bytes are identical to the ones seen after DER parsing. -/
  point : ShaReply.argument k.mem pubObject 64 = ShaReply.argument out.mem pubObject 64
  /-- The actual pre-call object determines the installed signature and status. -/
  signature : ∃ r s code, NormalizeResult sig r s (ShaReply.argument out.mem sigObject 64)
    code (ShaReply.argument k.mem sigObject 64) ∧ k.regs 10 = word code
  /-- Writes still end before the verifier's guard. -/
  scratch : PubScratch t.mem k.mem

/-- All the verifier's saved operands survive a service response. -/
theorem DerHeld.after {p : Nat → Word} (h : DerHeld r q) (keep : ParserKept q p) :
    DerHeld r p := by
  unfold ParserKept at keep
  simpa (disch := decide) only [DerHeld, PubLive, keep] using h

/-- Every admitted normalization reply yields the same readback
relationship and preserves all the earlier key bytes. -/
theorem NormalizeRequest.resume (call : NormalizeRequest v out j)
    (parsed : ParsedDer encode sig key left right v t a g out)
    (reply : NormalizeReply sig j k) : Normalized sig v t out k := by
  obtain ⟨r, s, status, bytes, norm, post⟩ := reply
  have frame : DerWrites out.mem k.mem := by
    rw [← call.1.memory]
    have writes := post.frame
    rw [call.1.live.1, call.1.object.1] at writes
    exact writes
  have installed : ShaReply.argument k.mem sigObject 64 = bytes := by
    rw [← call.1.object.1]
    exact ShaReply.reads (by rw [post.object.1]; rfl)
      (by rw [post.object.1]; decide) post.object.2
  rw [call.input] at norm
  exact ⟨post.link.trans call.1.saved.1, call.2.1.after post.kept, frame.point,
    ⟨r, s, status, installed.symm ▸ norm, post.result⟩, parsed.scratch.trans frame.scratch⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
