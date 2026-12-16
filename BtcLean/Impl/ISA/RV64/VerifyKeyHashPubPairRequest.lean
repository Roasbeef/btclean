import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubPair

/-!
  # The filled RV64 compact parser request

  The second compact call reads a complete array written by the
  two checked copies. Both ranges and the pinned context belong
  to the call state after the instruction that sets the link.

  Checked claims:
  * The parser receives the concatenation of the two DER payloads.
  * The destination, input and bounded scratch are separate and accessible.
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

/-- The full compact request and the saved frame at the parser entry. -/
structure AtPair (left right : List UInt8) (a e f : State) : Prop where
  /-- The context load and direct call form a checked path. -/
  path : CheckedTrace permissions e f
  /-- The populated parser request uses the return link for this call. -/
  request : ParserRequest f coreRV64SecpParseCompactBase (coreRV64ParseDerLaxBase + 564)
    coreRV64SecpParseCompact (left ++ right)
  /-- The verifier's destination receives the signature. -/
  dest : f.regs 11 = sigObject
  /-- The stack pointer, platform registers and guard register are preserved. -/
  live : DerLive a.regs f.regs
  /-- The saved registers have not been touched by the two copies. -/
  saved : DerSaved a.regs f.mem
  /-- The second request stays within the DER write footprint. -/
  frame : DerWrites a.mem f.mem

/-- The service's 64-byte input is the exact concatenation of the DER fields. -/
theorem AtPair.input (h : AtPair left right a e f) (pair : Pair32 body left right) :
    ShaReply.argument f.mem (f.regs 12) 64 = left ++ right := by
  have len := pair.split.1
  exact ShaReply.reads (by rw [len]; rfl) (by omega) h.request.source.2

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The call after both copies satisfies the compact parser contract
using the actual context, executable image and stack arguments. -/
theorem AfterRight.request (second : AfterRight left right a d e)
    (start : CheckerResumed hash signature key ptr address array r q digest s)
    (h : AtPubParse key s v t) (der : AtDer encode signature key v t w a)
    (size : hash.length = 20) (pair : Pair32 signature.dropLast left right) :
    ∃ f, AtPair left right a e f := by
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

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
