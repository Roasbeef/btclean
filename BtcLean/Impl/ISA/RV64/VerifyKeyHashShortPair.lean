import BtcLean.Impl.ISA.RV64.VerifyKeyHashShortRequest
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubPairReturn

/-!
  # The RV64 compact parser returns both measured objects

  The caller passed each compact integer after the checked padding
  scans. The existing compact contract therefore applies to the
  represented values, regardless of their original lengths.

  Checked claims:
  * All admitted replies restore the DER caller with success.
  * The key and both compact integers survive the return.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Short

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

open Core.SecpParse (Pair32 Faithful keyCode compactField_value)
variable {sig : Nat → Nat → Vector UInt8 64} {out j k l n o : State} {ok : Bool}


variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Each compact parser reply for the two in-range integers reaches
a checked return carrying the original parsed key and compact signature. -/
theorem success (filled : AtPair (compactField left) (compactField right) a e f)
    (start : CheckerResumed hash signature key ptr address array r q digest s)
    (h : AtPubParse key s v t) (der : AtDer encode signature key v t w a)
    (size : hash.length = 20) (good : Spend.keyParses key = true)
    (pair : ShortPair signature.dropLast left right pad skip)
    (lo : natOfBytes left < groupOrder) (hi : natOfBytes right < groupOrder)
    (reply : PairReply sig f g) :
    ∃ out, ParsedDer encode sig key (compactField left) (compactField right) v t a g out := by
  have lower : natOfBytes (compactField left) < groupOrder := by rw [compactField_value]; exact lo
  have upper : natOfBytes (compactField right) < groupOrder := by rw [compactField_value]; exact hi
  have post := filled.answer pair.compactPair lower upper reply
  have frame := filled.frame.trans (post.derWrites filled.live.1 filled.dest)
  have writes := h.writesBelow (der.scratch.trans frame.scratch)
  have image := writes.image start.memory.inputs.image
  have old := post.derSaved filled.live.1 filled.dest filled.saved
  obtain ⟨mapped, ex⟩ := (image.pubKey size).2.2
  obtain ⟨_, link, _, _, _, held⟩ := der.entry
  obtain ⟨before, y, path, inst, step, pc, keep, bit, same⟩ :=
    derGood mapped ex (filled.live.after post.kept) old held.1.1 (by rw [link]; decide)
      (writes.guard start.memory.inputs.guard) post.result
  rw [← post.link.trans filled.request.saved.1] at path
  refine ⟨y, ⟨before, y, path, inst, step, rfl⟩, pc.trans link, bit, held.restored keep,
    same.symm ▸ frame, same.symm ▸ der.scratch.trans frame.scratch, ?_, ?_⟩
  · rw [same, frame.point, der.point]
    exact ⟨by rw [keyCode, good]; rfl, rfl⟩
  · refine (pair.compactPair.compact lower upper).mpr ⟨rfl, ?_⟩
    rw [same, ← filled.dest]
    exact ShaReply.reads (by rw [post.object.1]; rfl)
      (by rw [post.object.1]; decide) post.object.2

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Short
