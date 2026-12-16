import BtcLean.Impl.ISA.RV64.VerifyKeyHashShortRight
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubPairRequest

/-!
  # The RV64 compact parser receives both variable-width integers

  The caller has filled all 64 input bytes, including the zeros
  before each significant part. It reloads the context and calls
  the same linked compact parser as the fixed-width case.

  Checked claims:
  * The request uses the checked link and two exact compact fields.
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


variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The call after both copies satisfies the compact parser contract
using the actual context, executable image and stack arguments. -/
theorem Right.request (second : Right left right pad skip a d e)
    (start : CheckerResumed hash signature key ptr address array r q digest s)
    (h : AtPubParse key s v t) (der : AtDer encode signature key v t w a)
    (size : hash.length = 20) (pair : ShortPair signature.dropLast left right pad skip) :
    ∃ f, AtPair (compactField left) (compactField right) a e f := by
  have frame := h.writesBelow (der.scratch.trans second.frame.scratch)
  have image := frame.image start.memory.inputs.image
  obtain ⟨mapped, ex⟩ := (image.pubKey size).2.2
  obtain ⟨f, path, pc, link, ctx, dst, src, live, mem⟩ := derPairCall mapped ex
    second.held.1 second.held.2 (image.context size).2.1
  rw [← second.pc] at path
  have installed := image.trace path
  have len := pair.split.1
  refine ⟨f, path, ⟨pc,
    ⟨(installed.crypto size).2.1, executable .secpParseCompact (by decide +kernel)⟩,
    ⟨link, by decide, ex.2.field 564 2 (by decide)⟩,
    ⟨ctx, (installed.context size).2.2⟩, ?_, ?_, ⟨?_, ?_⟩, ?_⟩,
    dst, live, mem.symm ▸ second.saved, mem.symm ▸ second.frame⟩
  · rw [live.1]
    exact ⟨by decide, by decide, writable (by decide) (by decide)⟩
  · rw [dst]
    exact writable (by decide) (by decide)
  · rw [src, len]
    exact readable (by decide)
  · rw [src, mem]
    exact second.bytes.contents
  · rw [live.1, dst, src, len]
    exact ⟨away (by decide), away (by decide), away (by decide)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Short
