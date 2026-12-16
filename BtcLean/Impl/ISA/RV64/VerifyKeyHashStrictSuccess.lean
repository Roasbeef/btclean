import BtcLean.Impl.ISA.RV64.VerifyKeyHashStrictRequests
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubPairReturn

/-!
  # The final RV64 compact service restores the verifier

  Both resume addresses lead to the same caller. The compact
  service returns one for two in-range values, which can include
  a zero. This leaves the later ECDSA test open.

  Checked claims:
  * The restored frame contains the original key and the represented pair.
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

open Core.SecpParse (CompactResult compactResult compactCode compactBody compactField_length
  retained_bound reset_digits)
variable {reset : Bool} {z y : State}

/-- Both final compact replies resume through their own checked
return sequences with status one and the original caller frame. -/
theorem returnFrom {reset : Bool}
    (mapped : Text.Mapped coreRV64ParseDerLaxBase coreRV64ParseDerLax m)
    (ex : TextAccess permissions coreRV64ParseDerLaxBase coreRV64ParseDerLax.size)
    (live : DerLive r q) (saved : DerSaved r m)
    (top : r 2 = pubFrame) (even : r 1 &&& ~~~1 = r 1)
    (guard : readLE m 0x6028 8 = 0xc0ffee) (ok : q 10 = 1) :
    Returns permissions ⟨resumeAt reset, q, m⟩ (fun t =>
      t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = 1 ∧ t.mem = m) := by
  cases reset
  · exact derGood mapped ex live saved top even guard ok
  exact clearReturn mapped ex live saved top even guard

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- At either final compact call the reply installs the exact
represented fields and the DER code returns one to the verifier.
A zero scalar can still fail the subsequent verification. -/
theorem Request.success (filled : Request reset left right a e f)
    (start : CheckerResumed hash signature key ptr address array r q digest s)
    (h : AtPubParse key s v t) (der : AtDer encode signature key v t w a)
    (size : hash.length = 20) (good : Spend.keyParses key = true)
    (pair : Pair32 body left right)
    (lo : natOfBytes left < groupOrder) (hi : natOfBytes right < groupOrder)
    (reply : PairReply sig f g) :
    ∃ out, ParsedDer encode sig key left right v t a g out := by
  obtain ⟨code, bytes, ok, post⟩ := reply
  rw [filled.input pair] at ok
  obtain ⟨rfl, rfl⟩ := (pair.compact lo hi).mp ok
  have frame := filled.frame.trans (post.derWrites filled.held.1.1 filled.dest)
  have writes := h.writesBelow (der.scratch.trans frame.scratch)
  have image := writes.image start.memory.inputs.image
  have old := post.derSaved filled.held.1.1 filled.dest filled.saved
  obtain ⟨mapped, ex⟩ := (image.pubKey size).2.2
  obtain ⟨_, link, _, _, _, held⟩ := der.entry
  obtain ⟨before, y, path, inst, step, pc, keep, bit, same⟩ :=
    returnFrom (reset := reset) mapped ex (filled.held.1.after post.kept) old held.1.1
      (by rw [link]; decide)
      (writes.guard start.memory.inputs.guard) post.result
  rw [← post.link.trans filled.request.saved.1] at path
  refine ⟨y, ⟨before, y, path, inst, step, rfl⟩, pc.trans link, bit, held.restored keep,
    same.symm ▸ frame, same.symm ▸ der.scratch.trans frame.scratch, ?_, ?_⟩
  · rw [same, frame.point, der.point]
    exact ⟨by rw [keyCode, good]; rfl, rfl⟩
  · refine (pair.compact lo hi).mpr ⟨rfl, ?_⟩
    rw [same, ← filled.dest]
    exact ShaReply.reads (by rw [post.object.1]; rfl)
      (by rw [post.object.1]; decide) post.object.2

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Strict
