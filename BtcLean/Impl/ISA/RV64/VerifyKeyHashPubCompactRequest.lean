import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubCompact

/-!
  # The exact RV64 request for two zero scalars

  The request reads the input from the temporary stack array. The
  compact output belongs to the verifier while all callee scratch
  lies strictly below the current parser frame.

  Checked claims:
  * The prologue supplies the same context and the full zero input.
  * All call, return and argument ranges meet their access conditions.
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

/-- The lax DER parser has taken the checked path through its spills
and stores, leaving a well-formed compact initialization request. -/
structure AtCompact (a b : State) : Prop where
  /-- The prologue reaches the linked service in finitely many steps. -/
  path : CheckedTrace permissions a b
  /-- The link, argument and saved registers contain their measured values. -/
  entry : CompactEntry a.regs b
  /-- The only changes were the spills, guard and eight stores of zero. -/
  writes : b.mem = derSave a.mem a.regs
  /-- The compact parser can read and write the exact argument ranges. -/
  request : ParserRequest b coreRV64SecpParseCompactBase (coreRV64ParseDerLaxBase + 82)
    coreRV64SecpParseCompact zero

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Every reached DER call supplies the linked compact parser with
a writable signature object and the full 64-byte zero input. -/
theorem AtDer.initialize (der : AtDer encode signature key v t w a)
    (start : CheckerResumed hash signature key ptr address array r q digest s)
    (h : AtPubParse key s v t) (size : hash.length = 20) :
    ∃ b, AtCompact a b := by
  have frame := h.writesBelow der.scratch
  have image := frame.image start.memory.inputs.image
  obtain ⟨mapped, ex⟩ := (image.pubKey size).2.2
  obtain ⟨got, slot, _⟩ := image.context size
  obtain ⟨pc, _, dst, _, _, held⟩ := der.entry
  obtain ⟨b, path, entry, mem⟩ := derCompactCall mapped ex held.1.1 dst got slot
    (image.header size).2 (frame.guard start.memory.inputs.guard)
  rw [← pc] at path
  have installed := image.trace path
  have ⟨site, link, ctx, dest, src, live⟩ := entry
  refine ⟨b, path, entry, mem, site,
    ⟨(installed.crypto size).2.1, executable .secpParseCompact (by decide +kernel)⟩,
    ⟨link, by decide, ex.2.field 82 2 (by decide)⟩,
    ⟨ctx, (installed.context size).2.2⟩, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [live.1.1]
    exact ⟨by decide, by decide, writable (by decide) (by decide)⟩
  · rw [dest]
    exact writable (by decide) (by decide)
  · rw [src]
    exact readable (by decide)
  · rw [src, mem]
    exact derZero_bytes _
  · rw [live.1.1, dest, src]
    exact ⟨away (by decide), away (by decide), away (by decide)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
