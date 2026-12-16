import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubVerifyRequest

/-!
  # The RV64 ECDSA verification reply

  The integer result is constrained by the mathematical check
  on the actual three arguments. Only the service's private stack
  and volatile registers may change before the saved link resumes.

  Checked claims:
  * Each measured verification request admits a response.
  * Every admitted response preserves the verifier's frame and live registers.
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

/-- The verification service has an integer result and no output region. -/
structure VerifyABI (l n : State) (code : Nat) : Prop where
  /-- Control returns through the incoming link register. -/
  link : n.pc = l.regs 1
  /-- The C integer code is returned in x10. -/
  result : n.regs 10 = word code
  /-- All nonvolatile and platform registers keep their original values. -/
  kept : ParserKept l.regs n.regs
  /-- The service may change only the bounded scratch below its caller. -/
  frame : Framed l.mem n.mem 0x7000 ((l.regs 2).toNat - 0x7000)

/-- The three pointed-to operands determine the service result by
the common low-S ECDSA contract. -/
def VerifyReply (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (l n : State) : Prop :=
  ∃ point r s code, VerifyResult encode sig point r s (ShaReply.argument l.mem (l.regs 13) 64)
    (ShaReply.argument l.mem (l.regs 11) 64) (ShaReply.argument l.mem (l.regs 12) 32) code ∧
    VerifyABI l n code

/-- The original key and the normalizer's actual pair witness an
admissible reply, leaving all memory unchanged. -/
theorem VerifyRequest.reply (call : VerifyRequest v k l)
    (parsed : ParsedDer encode sig key left right v t a g out)
    (norm : Normalized sig v t out k) (h : AtPubParse key s v t) :
    ∃ n, VerifyReply encode sig l n := by
  obtain ⟨point, pk⟩ : ∃ p, parseSec1 key = some p := by
    cases eq : parseSec1 key with
    | none => exact (Nat.one_ne_zero (parsed.publicKey.zero_iff.mpr eq)).elim
    | some p => exact ⟨p, rfl⟩
  obtain ⟨x, y, status, normal, _⟩ := norm.signature
  obtain ⟨keyObj, sigObj, _⟩ := call.inputs norm h
  let msg := ShaReply.argument l.mem (l.regs 12) 32
  have width : msg.length = 32 := by simp [msg, ShaReply.argument]
  let result := verifyCode point x (Ecdsa.normalizeS y) msg
  let n : State := ⟨l.regs 1, put l.regs 10 (word result), l.mem⟩
  refine ⟨n, point, x, Ecdsa.normalizeS y, result, ?_, rfl, rfl, ?_, fun _ _ _ => rfl⟩
  · rw [keyObj, sigObj, ((Core.SecpParse.parsed pk).mp parsed.publicKey).2, normal.low.1]
    exact verifyResult encode sig pk normal.1 normal.low.2 width
  · intro i hi
    have ne : i ≠ 10 := by rintro rfl; simp at hi
    exact ite_eq_right ne

/-- Verification preserves all registers needed for the checked epilogue. -/
theorem PubLive.after {p : Nat → Word} (h : PubLive r q) (keep : ParserKept q p) :
    PubLive r p := by
  unfold ParserKept at keep
  simpa (disch := decide) only [PubLive, keep] using h

/-- Verification returns to the SLTU instruction with the client's
live state and saved words intact for any permitted scratch changes. -/
theorem VerifyRequest.resume (call : VerifyRequest v k l) (norm : Normalized sig v t out k)
    (reply : VerifyReply encode sig l n) :
    n.pc = coreRV64PubKeyVerifyBase + 168 ∧ PubLive v.regs n.regs ∧ PubScratch t.mem n.mem := by
  obtain ⟨_, _, _, _, _, abi⟩ := reply
  refine ⟨abi.link.trans call.call.saved.1, call.call.live.after abi.kept, norm.scratch.trans ?_⟩
  intro p width gap
  rw [← call.call.memory]
  exact abi.frame _ _ (by rw [call.call.live.1]; exact gap.storeField 0 _ (by decide))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
