import BtcLean.Impl.ISA.RV64.VerifyKeyHashShortCalls

/-!
  # The left RV64 copy and the remaining right input

  Recover the total length and both headers from the checker.
  The first scan and copy leave the second payload untouched,
  including its own leading zeros.

  Checked claims:
  * The first copy installs the exact 32-byte compact encoding.
  * The saved pointer and size name the complete second payload.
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


/-- The first copy has returned to the right count test. The complete
second input and the upper zero slot are still present. -/
structure Left (left right : List UInt8) (pad skip : Nat) (a c d : State) : Prop where
  /-- The actual source starts after the tag, length and measured zeros. -/
  path : ∃ z, CheckedTrace permissions c z ∧
    Moved false (signatureBuffer + 4 + word pad) left.length z d
  /-- Control has returned to the right-hand size check. -/
  pc : d.pc = coreRV64ParseDerLaxBase + 316
  /-- The original DER input, output and context survive. -/
  held : PairHeld a.regs d.regs
  /-- The saved registers point at the complete second payload. -/
  offset : d.regs 9 + d.regs 22 = signatureBuffer + word (6 + (pad + left.length)) ∧
    d.regs 23 = word (skip + right.length)
  /-- All original register saves and the guard survive. -/
  saved : DerSaved a.regs d.mem
  /-- Only the DER scratch and destination object may have changed. -/
  frame : DerWrites a.mem d.mem
  /-- The lower slot contains exactly the first compact integer. -/
  first : Core.ScriptRange d.mem derInput (derInput + 32) (compactField left)
  /-- The upper slot is still zero. -/
  zero : EmptySlot true d.mem
  /-- The second integer remains at its original position in the signature. -/
  last : Core.ScriptRange d.mem (signatureBuffer + word (6 + (pad + left.length)))
    (signatureBuffer + word (6 + (pad + left.length)) + word (skip + right.length))
    (shortContent right skip)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The measured DER headers determine the first call. It copies the
significant suffix while preserving the right cursor and its source. -/
theorem copyLeft (init : AtCompact a b)
    (start : CheckerResumed hash signature key ptr address array r q digest s)
    (h : AtPubParse key s v t) (der : AtDer encode signature key v t w a)
    (size : hash.length = 20) (pair : ShortPair signature.dropLast left right pad skip)
    (reply : CompactReply b c) : ∃ d, Left left right pad skip a c d := by
  obtain ⟨pc, kept, saved, frame, _⟩ := init.resumed reply
  obtain ⟨lower, upper⟩ := zeroes init reply
  have fields := inputs init start h der pair reply
  have raw := fields.2.2.2.2.2.2.1
  have tail := fields.2.2.2.2.2.2.2
  have image := (h.writesBelow (der.scratch.trans frame.scratch)).image start.memory.inputs.image
  obtain ⟨mapped, ex⟩ := (image.pubKey size).2.2
  obtain ⟨_, _, _, src, count, _⟩ := der.entry
  have held : PairHeld a.regs c.regs := ⟨kept.1, kept.2.2.1.trans src, kept.2.2.2⟩
  have lp : (shortContent left pad).length = pad + left.length := by simp [shortContent]
  have rp : (shortContent right skip).length = skip + right.length := by simp [shortContent]
  have fit := pair.fit
  have len := kept.2.1.trans count
  rw [pair.length, ← lp, ← rp] at len
  obtain ⟨u, one, pc1, hold, total, length, pos, same⟩ :=
    first mapped ex held (by omega) len fields
  rw [← pc] at one
  have positive := pair.left.1
  obtain ⟨y, two, pc2, live, data, bias, width, off, last, mem⟩ :=
    second mapped ex hold (by omega) (by omega) total length pos fields
  rw [← pc1, ← same] at two
  rw [lp] at width off raw tail
  rw [rp] at last tail
  have cursor : Cursor false a.regs y.regs y.regs (signatureBuffer + 4) (pad + left.length) :=
    ⟨live, data, bias, width, rfl, rfl⟩
  have endOk : (signatureBuffer + 4 + word (pad + left.length)).toNat ≤ 0x90000000 := by
    simp [signatureBuffer, word]
    omega
  obtain ⟨z, three, entry, args, regs, idx, eq⟩ :=
    call mapped ex cursor pair.left (by omega) pair.first raw (by decide) endOk
  rw [show site false = coreRV64ParseDerLaxBase + 284 from rfl, ← pc2, ← mem] at three
  have via := (one.trans two).trans three
  obtain ⟨d, copy⟩ := copied args entry (image.trace via) size pair.left
    (eq.symm ▸ raw) (by decide) endOk
  have still := regs.after copy.kept
  obtain ⟨keptIdx, keptLen⟩ := idx
  have next : signatureBuffer + 4 + word (pad + left.length) + 2 =
      signatureBuffer + word (6 + (pad + left.length)) := by
    rw [show word (6 + (pad + left.length)) = (4 + 2 : Word) + word (pad + left.length) from
      BitVec.ofNat_add _ _]
    ac_rfl
  rw [next] at tail
  refine ⟨d, ⟨z, via, copy⟩, copy.pc, still, ⟨?_, ?_⟩, copy.saved (eq.symm ▸ saved),
    frame.trans (eq ▸ copy.frame), copy.field (eq.symm ▸ lower) (payload (eq.symm ▸ raw)),
    copy.upperEmpty (eq.symm ▸ upper), copy.source (eq.symm ▸ tail) ?_⟩
  · rw [still.2.1, copy.kept 22 (by decide), keptIdx, off]
  · exact (copy.kept 23 (by decide)).trans (keptLen.trans last)
  simp [signatureBuffer, word]
  omega

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Short
