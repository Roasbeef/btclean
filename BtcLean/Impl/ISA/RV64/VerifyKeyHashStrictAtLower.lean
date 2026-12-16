import BtcLean.Impl.ISA.RV64.VerifyKeyHashStrictInputs
import BtcLean.Impl.ISA.RV64.VerifyKeyHashStrictLower
import BtcLean.Impl.ISA.RV64.VerifyKeyHashShortSecond

/-!
  # From RV64 compact initialization to the lower decision

  The first two length checks preserve both measured inputs.
  The first scan ends at the copy stub or enters the upper
  scan with the overflow marker set.

  Checked claims:
  * Both payloads and saved words refer to the same checked path.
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

/-- The start of the second INTEGER follows both tag and length pairs
and the first complete payload, including its optional sign byte. -/
def secondPtr (left : List UInt8) (pad : Nat) : Word :=
  signatureBuffer + word (6 + (pad + left.length))

/-- At the lower decision both slots are zero and both measured
sources remain accessible. A fitting lower suffix selects memcpy.
Otherwise the current state already starts the second scan. -/
structure AtLower (left right : List UInt8) (pad skip : Nat) (a c z : State) : Prop where
  /-- Both length checks and the first scan are part of the checked path. -/
  path : CheckedTrace permissions c z
  /-- The original registers needed by both subsequent calls survive. -/
  held : PairHeld a.regs z.regs
  /-- The upper cursor covers the entire second payload. -/
  offset : z.regs 22 = word (6 + (pad + left.length)) ∧ z.regs 23 = word (skip + right.length)
  /-- The original spills are intact. -/
  saved : DerSaved a.regs z.mem
  /-- Writes stay in the DER frame and signature destination. -/
  frame : DerWrites a.mem z.mem
  /-- The lower and upper temporary slots still contain zeros. -/
  slots : EmptySlot false z.mem ∧ EmptySlot true z.mem
  /-- The source names the exact remaining first digits. -/
  raw : Core.ScriptRange z.mem (signatureBuffer + 4 + word pad)
    (signatureBuffer + 4 + word (pad + left.length)) left
  /-- The next field still includes its original sign byte. -/
  tail : Core.ScriptRange z.mem (secondPtr left pad)
    (secondPtr left pad + word (skip + right.length)) (shortContent right skip)
  /-- The measured suffix determines the next call or overflow marker. -/
  route : if left.length ≤ 32 then z.pc = coreRV64MemcpyPLTBase ∧
    Args false (signatureBuffer + 4 + word pad) left.length z.regs
    else z.pc = site true ∧ z.regs 8 = 1

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- After initialization both length checks reach the first scan
and select the measured copy or the wide branch. -/
theorem reachLower (init : AtCompact a b)
    (start : CheckerResumed hash signature key ptr address array r q digest s)
    (h : AtPubParse key s v t) (der : AtDer encode signature key v t w a)
    (size : hash.length = 20) (pair : StrictFields signature.dropLast left right pad skip)
    (reply : CompactReply b c) : ∃ z, AtLower left right pad skip a c z := by
  obtain ⟨pc, kept, saved, frame, _⟩ := init.resumed reply
  obtain ⟨low, high⟩ := Short.zeroes init reply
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
    Short.first mapped ex held (by omega) len fields
  rw [← pc] at one
  have positive := pair.left.2.1
  obtain ⟨y, two, pc2, live, data, bias, width, off, last, mem⟩ :=
    Short.second mapped ex hold (by omega) (by omega) total length pos fields
  rw [← pc1, ← same] at two
  rw [lp] at width off raw tail
  rw [rp] at last tail
  have cursor : Cursor false a.regs y.regs y.regs (signatureBuffer + 4) (pad + left.length) :=
    ⟨live, data, bias, width, rfl, rfl⟩
  have endOk : (signatureBuffer + 4 + word (pad + left.length)).toNat ≤ 0x90000000 := by
    simp [signatureBuffer, word]
    omega
  have nz : y.regs 23 ≠ 0 := by
    intro eq
    have val := congrArg BitVec.toNat (last.symm.trans eq)
    have pos := pair.right.2.1
    simp [word] at val
    omega
  obtain ⟨z, three, live', idx, len', eq, route⟩ :=
    lower mapped ex cursor nz pair.left (by omega) raw (by decide) endOk
  rw [show site false = coreRV64ParseDerLaxBase + 284 from rfl, ← pc2, ← mem] at three
  have next : signatureBuffer + 4 + word (pad + left.length) + 2 =
      secondPtr left pad := by
    rw [secondPtr, show word (6 + (pad + left.length)) = (4 + 2 : Word) +
      word (pad + left.length) from BitVec.ofNat_add _ _]
    ac_rfl
  rw [next] at tail
  exact ⟨z, (one.trans two).trans three, live', ⟨idx.trans off, len'.trans last⟩,
    eq.symm ▸ saved, eq.symm ▸ frame, ⟨eq.symm ▸ low, eq.symm ▸ high⟩,
    eq.symm ▸ payload raw, eq.symm ▸ tail, route⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Strict
