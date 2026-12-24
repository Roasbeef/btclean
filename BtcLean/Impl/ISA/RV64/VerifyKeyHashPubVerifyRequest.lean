import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubNormalized

/-!
  # The RV64 ECDSA verification arguments

  After normalization, the linked call reads a signature, a
  digest and a key. These must be the ones seen on this path
  at the normalization return, hash return and DER return.

  Checked claims:
  * The service receives three disjoint, readable objects separate from its scratch.
  * The digest pointer reads all 32 original bytes even after both parsers.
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
  {script signature key : List UInt8} {s t u v w : State} {digest : Hash256}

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

/-- The original hash result remains above the checker's private writes. -/
theorem PubWrites.message (frame : PubWrites m heap) :
    ShaReply.argument heap hashResult 32 = ShaReply.argument m hashResult 32 := by
  apply sameArgument
  intro i hi
  exact frame _ _ ((away (by decide)).field i 1 (Nat.succ_le_of_lt (show i < 32 from hi)))

/-- The verifier calls the ECDSA service with a normalized signature,
the digest returned to its caller and the live public key object. -/
structure VerifyRequest (v k l : State) : Prop where
  /-- The original verifier reaches the pinned service entry. -/
  call : SecpCall v k l coreRV64SecpVerifyBase (coreRV64PubKeyVerifyBase + 168)
    coreRV64SecpVerify
  /-- The digest register points to 32 readable bytes. -/
  message : l.regs 12 = hashResult ∧ Span permissions.readable (l.regs 12) 32
  /-- The key register points to the complete 64-byte parser object. -/
  point : l.regs 13 = pubObject ∧ Span permissions.readable (l.regs 13) 64
  /-- All three objects are distinct and above the private scratch. -/
  separate : DisjointRead (l.regs 11) 64 (l.regs 12) 32 ∧
    DisjointRead (l.regs 11) 64 (l.regs 13) 64 ∧ DisjointRead (l.regs 12) 32 (l.regs 13) 64 ∧
    DisjointRead 0x7000 ((l.regs 2).toNat - 0x7000) (l.regs 12) 32 ∧
    DisjointRead 0x7000 ((l.regs 2).toNat - 0x7000) (l.regs 13) 64

/-- For either normalization status the next service request satisfies
the checked context, target, argument and scratch conditions. -/
theorem Normalized.verify [supplied : Core.CallerMemory (BitVec 64)]
    (norm : Normalized sig v t out k)
    (h : AtPubParse key s v t) (source : ScriptImage script s.mem)
    (size : script.length ≤ 10000) : ∃ l, VerifyRequest v k l := by
  have loaded := (h.writesBelow norm.scratch).image source
  obtain ⟨mapped, ex, _⟩ := loaded.pubKey size
  obtain ⟨l, path, pc, link, ctx, obj, msg, point, live, mem⟩ :=
    callVerify mapped ex norm.held (loaded.context size).2.1
  rw [← norm.pc] at path
  have installed := loaded.trace path
  refine ⟨l, installed.secpCall size path mem pc (installed.crypto size).2.2.2
    (executable .secpVerify (by decide +kernel)) link
    ⟨by decide, ex.2.field 168 2 (by decide)⟩ ctx obj live, ⟨msg, ?_⟩, ⟨point, ?_⟩, ?_⟩
  · rw [msg]
    exact readable (by decide)
  · rw [point]
    exact readable (by decide)
  · rw [obj, msg, point, live.1]
    exact ⟨away (by decide), away (by decide), away (by decide),
      away (by decide), away (by decide)⟩

/-- The ECDSA body receives the two objects and the original digest
from this exact chain of caller states. -/
theorem VerifyRequest.inputs (call : VerifyRequest v k l) (norm : Normalized sig v t out k)
    (h : AtPubParse key s v t) :
    ShaReply.argument l.mem (l.regs 13) 64 = ShaReply.argument out.mem pubObject 64 ∧
    ShaReply.argument l.mem (l.regs 11) 64 = ShaReply.argument k.mem sigObject 64 ∧
    ShaReply.argument l.mem (l.regs 12) 32 = ShaReply.argument s.mem hashResult 32 := by
  rw [call.call.memory, call.point.1, call.call.object.1, call.message.1, norm.point,
    (h.writesBelow norm.scratch).message]
  exact ⟨rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
