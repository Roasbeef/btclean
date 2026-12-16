import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubPairReply

/-!
  # The RV64 DER return with two parsed objects

  The full compact response takes the return-one branch.
  The two outputs in the verifier frame remain readable after
  restoring the DER caller's stack pointer and guard.

  Checked claims:
  * Every in-range response returns one at the verifier's next test.
  * Both opaque objects read back as the admitted parser results.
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

/-- The parser returned to the verifier with both objects in its frame. -/
structure ParsedDer (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (key left right : List UInt8) (v t a g out : State) : Prop where
  /-- A finite checked path ends at a checked return. -/
  path : Returns permissions g (· = out)
  /-- The return targets the verifier's DER status test. -/
  pc : out.pc = coreRV64PubKeyVerifyBase + 140
  /-- The parser reports success in the actual result register. -/
  ok : out.regs 10 = 1
  /-- The original verifier frame and its live arguments are back. -/
  held : DerHeld v.regs out.regs
  /-- The DER parser leaves the verifier's key object alone. -/
  frame : DerWrites a.mem out.mem
  /-- All nested writes stay below the verifier guard. -/
  scratch : PubScratch t.mem out.mem
  /-- The verifier reads the original parsed key. -/
  publicKey : KeyResult encode key 1 (ShaReply.argument out.mem pubObject 64)
  /-- The verifier reads the represented integer pair in order. -/
  scalars : CompactResult sig (left ++ right) 1 (ShaReply.argument out.mem sigObject 64)

/-- A compact reply cannot change the DER frame pointer or its live registers. -/
theorem DerLive.after {k : Nat → Word} (h : DerLive r q) (keep : ParserKept q k) :
    DerLive r k := by
  unfold ParserKept at keep
  simpa (disch := decide) only [DerLive, keep] using h

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Every admissible full compact response with these in-range scalars
reaches the verifier with both objects and status one. -/
theorem AtPair.success (filled : AtPair left right a e f)
    (start : CheckerResumed hash signature key ptr address array r q digest s)
    (h : AtPubParse key s v t) (der : AtDer encode signature key v t w a)
    (size : hash.length = 20) (good : Spend.keyParses key = true)
    (pair : Pair32 signature.dropLast left right)
    (lo : natOfBytes left < groupOrder) (hi : natOfBytes right < groupOrder)
    (reply : PairReply sig f g) : ∃ out, ParsedDer encode sig key left right v t a g out := by
  have post := filled.answer pair lo hi reply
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
  · refine (pair.compact lo hi).mpr ⟨rfl, ?_⟩
    rw [same, ← filled.dest]
    exact ShaReply.reads (by rw [post.object.1]; rfl)
      (by rw [post.object.1]; decide) post.object.2

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
