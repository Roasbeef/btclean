import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubEnter
import BtcLean.Impl.ISA.Core.SecpParse

/-!
  # RV64 entry conditions for the two secp256k1 parsers

  Both parsers write a 64-byte object separate from their input.
  The entry conditions use the linked service bytes, the installed
  context and the actual argument registers. Only the public key
  parser takes a variable input length.

  Checked claims:
  * At the reached public key call all read and write ranges fit.
  * The entire input slice equals the second unlocking push.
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

/-- The crypto entry has a checked site, an executable return link,
the linked context and separate scratch, source and destination ranges. -/
structure ParserRequest (s : State) (site link : Word) (image : Array (BitVec 8))
    (input : List UInt8) : Prop where
  /-- The PC is the linked parser entry. -/
  pc : s.pc = site
  /-- The pinned symbol is mapped and executable. -/
  text : Text.Mapped site image s.mem ∧ TextAccess permissions site image.size
  /-- The link names a halfword-aligned instruction in the calling code. -/
  saved : s.regs 1 = link ∧ TextAccess permissions link 2
  /-- The first argument addresses the entire relocated read-only context. -/
  context : s.regs 10 = coreRV64SecpContextBase ∧
    Text.Mapped coreRV64SecpContextBase coreRV64SecpContextLoaded s.mem ∧
    coreRV64SecpContextLoaded.size = 208 ∧ Span permissions.readable coreRV64SecpContextBase 208 ∧
    Span (fun a => ¬permissions.writable a) coreRV64SecpContextBase 208
  /-- The stack is aligned and supports bounded private scratch. -/
  scratch : (s.regs 2).toNat % 16 = 0 ∧ 0x7000 ≤ (s.regs 2).toNat ∧
    Span permissions.writable 0x7000 ((s.regs 2).toNat - 0x7000)
  /-- The output object is completely writable. -/
  dest : Span permissions.writable (s.regs 11) 64
  /-- All input bytes are present and readable. -/
  source : Span permissions.readable (s.regs 12) input.length ∧
    ∀ j, ∀ hj : j < input.length, s.mem (s.regs 12 + word j) = input[j].toBitVec
  /-- The three ranges are pairwise disjoint. -/
  apart : DisjointRead (s.regs 11) 64 (s.regs 12) input.length ∧
    DisjointRead 0x7000 ((s.regs 2).toNat - 0x7000) (s.regs 11) 64 ∧
    DisjointRead 0x7000 ((s.regs 2).toNat - 0x7000) (s.regs 12) input.length

/-- The verifier passes the copied key and its exact length. -/
def PublicRequest (key : List UInt8) (s : State) : Prop :=
  ParserRequest s coreRV64SecpPubKeyParseBase (coreRV64PubKeyVerifyBase + 124)
    coreRV64SecpPubKeyParse key ∧
  s.regs 2 = pubFrame ∧ s.regs 11 = pubObject ∧ s.regs 12 = checkedKey ∧
  s.regs 13 = word key.length

/-- The ABI input slice recovers the entire public key byte for byte. -/
theorem PublicRequest.input (h : PublicRequest key s) (bound : key.length ≤ 65) :
    ShaReply.argument s.mem (s.regs 12) (s.regs 13) = key :=
  ShaReply.reads h.2.2.2.2 (by omega) h.1.source.2

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The executed key path supplies every parser precondition from
the installed image, the checker bytes and the fixed stack layout. -/
theorem AtPubParse.request (h : AtPubParse key s v t)
    (initial : ScriptImage script s.mem) (size : script.length ≤ 10000) (bound : key.length ≤ 65) :
    PublicRequest key t := by
  have image := (initial.trace h.dispatch).trace h.path
  obtain ⟨pc, link, ctx, dest, src, width, live, _⟩ := h.entry
  obtain ⟨_, _, context⟩ := image.context size
  have lo : checkedKey.toNat = 29904 := rfl
  refine ⟨⟨pc, ⟨(image.crypto size).1, executable .secpPubKeyParse (by decide +kernel)⟩,
    ⟨link, by decide, (image.pubKey size).2.1.2.field 124 2 (by decide)⟩, ⟨ctx, context⟩,
    ?_, ?_, ⟨?_, h.bytes.contents⟩, ?_⟩, live.1, dest, src, width⟩
  · rw [live.1]
    exact ⟨by decide, by decide, writable (by decide) (by decide)⟩
  · rw [dest]
    exact writable (by decide) (by decide)
  · rw [src]
    exact readable (by omega)
  · rw [live.1, dest, src]
    have sp : pubFrame.toNat = 29648 := rfl
    have dst : pubObject.toNat = 29656 := rfl
    have low : (0x7000 : Word).toNat = 28672 := rfl
    exact ⟨away (by omega), away (by decide), away (by omega)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
