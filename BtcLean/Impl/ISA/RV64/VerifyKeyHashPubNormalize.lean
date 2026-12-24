import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubSecpCall

/-!
  # The RV64 in-place normalization request

  The two object arguments alias at the linked call. The
  service reads the previous compact object before installing
  the new one. Its output register reports whether S changed.

  Checked claims:
  * The normalizer receives exactly the DER result in both pointer registers.
  * Every successful compact parse gives at least one normalization response.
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

/-- The normalization call uses the same signature pointer for input and output. -/
def NormalizeRequest (v out j : State) : Prop :=
  SecpCall v out j coreRV64SecpSignatureNormalizeBase (coreRV64PubKeyVerifyBase + 154)
    coreRV64SecpSignatureNormalize ∧ DerHeld v.regs j.regs ∧
  j.regs 12 = j.regs 11 ∧ Span permissions.writable (j.regs 11) 64

/-- The result follows from the pre-call signature bytes and the exact
output object written to the second argument. -/
def NormalizeReply (sig : Nat → Nat → Vector UInt8 64) (j k : State) : Prop :=
  ∃ r s code bytes, NormalizeResult sig r s (ShaReply.argument j.mem (j.regs 12) 64) code bytes ∧
    ParserReply j k code bytes

/-- A successful DER return selects the linked normalizer with executable
text and an in-place, readable and writable signature object. -/
theorem ParsedDer.normalize [supplied : Core.CallerMemory (BitVec 64)]
    (parsed : ParsedDer encode sig key left right v t a g out)
    (h : AtPubParse key s v t) (source : ScriptImage script s.mem)
    (size : script.length ≤ 10000) : ∃ j, NormalizeRequest v out j := by
  have loaded := (h.writesBelow parsed.scratch).image source
  obtain ⟨mapped, ex, _⟩ := loaded.pubKey size
  obtain ⟨j, path, pc, link, ctx, dst, src, held, mem⟩ :=
    callNormalize mapped ex parsed.held parsed.ok (loaded.context size).2.1
  rw [← parsed.pc] at path
  have installed := loaded.trace path
  refine ⟨j, installed.secpCall size path mem pc (installed.crypto size).2.2.1
    (executable .secpNormalize (by decide +kernel)) link
    ⟨by decide, ex.2.field 154 2 (by decide)⟩ ctx dst held.1, held, src.trans dst.symm, ?_⟩
  rw [dst]
  exact writable (by decide) (by decide)

/-- The two incoming pointer registers address the parser's actual output. -/
theorem NormalizeRequest.input (h : NormalizeRequest v out j) :
    ShaReply.argument j.mem (j.regs 12) 64 = ShaReply.argument out.mem sigObject 64 := by
  rw [h.2.2.1, h.1.object.1, h.1.memory]

/-- The represented pair of scalars gives a legal in-place normalization
reply, including the changed-S code and complete normalized object. -/
theorem NormalizeRequest.reply (h : NormalizeRequest v out j)
    (parsed : ParsedDer encode sig key left right v t a g out)
    (pair : Pair32 body left right) : ∃ k, NormalizeReply sig j k := by
  obtain ⟨lo, hi⟩ := pair.inRange parsed.scalars
  have obj := ((pair.compact lo hi).mp parsed.scalars).2
  have norm := normalizeResult sig lo hi
  obtain ⟨k, post⟩ := ParserReply.realize j (normalizeCode (natOfBytes right))
    (sig (natOfBytes left) (Ecdsa.normalizeS (natOfBytes right))).toList (by simp)
  exact ⟨k, _, _, _, _, by rw [h.input, obj]; exact norm, post⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
