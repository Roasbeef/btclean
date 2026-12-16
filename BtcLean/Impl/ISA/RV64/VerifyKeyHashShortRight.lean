import BtcLean.Impl.ISA.RV64.VerifyKeyHashShortLeft

/-!
  # The right RV64 copy completes the compact pair

  The second scan starts at the offset retained across the
  first copy. The earlier slot survives the final copy.

  Checked claims:
  * The upper slot contains the right-aligned second field.
  * The returned flag, registers and all 64 bytes reach the context load.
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


/-- The right copy has returned with two complete compact integers
in the temporary and the overflow flag clear. -/
structure Right (left right : List UInt8) (pad skip : Nat) (a d e : State) : Prop where
  /-- The source pointer accounts for both tags, lengths and zero runs. -/
  path : ∃ z, CheckedTrace permissions d z ∧
    Moved true (signatureBuffer + word (6 + (pad + left.length)) + word skip) right.length z e
  /-- The saved return link resumes at the context load. -/
  pc : e.pc = coreRV64ParseDerLaxBase + 550
  /-- The input, output and context survive without an overflow. -/
  held : PairHeld a.regs e.regs ∧ e.regs 8 = 0
  /-- The original registers and guard remain saved. -/
  saved : DerSaved a.regs e.mem
  /-- No writes escape the scratch or signature object. -/
  frame : DerWrites a.mem e.mem
  /-- The actual memory holds the two right-aligned fields in order. -/
  bytes : Core.ScriptRange e.mem derInput (derInput + 64)
    (compactField left ++ compactField right)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The right scan and copy leave both exact compact values in the
temporary array, independently of the number of leading zeros. -/
theorem Left.copyRight (first : Left left right pad skip a c d)
    (start : CheckerResumed hash signature key ptr address array r q digest s)
    (h : AtPubParse key s v t) (der : AtDer encode signature key v t w a)
    (size : hash.length = 20) (pair : ShortPair signature.dropLast left right pad skip) :
    ∃ e, Right left right pad skip a d e := by
  have frame := h.writesBelow (der.scratch.trans first.frame.scratch)
  have image := frame.image start.memory.inputs.image
  obtain ⟨mapped, ex⟩ := (image.pubKey size).2.2
  have fit := pair.fit
  have pos := pair.right.1
  have low : 0x4000000 ≤ (signatureBuffer + word (6 + (pad + left.length))).toNat := by
    simp [signatureBuffer, word]
    omega
  have high : (signatureBuffer + word (6 + (pad + left.length)) +
      word (skip + right.length)).toNat ≤ 0x90000000 := by
    simp [signatureBuffer, word]
    omega
  obtain ⟨y, path, pc, held, flag, idx, len, same⟩ :=
    rightStart mapped ex first.held first.offset.2 (by omega) (by omega)
  rw [← first.pc] at path
  have cursor : Cursor true a.regs d.regs y.regs
      (signatureBuffer + word (6 + (pad + left.length))) (skip + right.length) :=
    ⟨held, flag, by rw [idx, held.2.1]; simpa only [first.held.2.1] using first.offset.1, len⟩
  obtain ⟨z, next, entry, args, live, clear, mem⟩ :=
    call mapped ex cursor pair.right (by omega) pair.second first.last low high
  rw [show site true = coreRV64ParseDerLaxBase + 332 from rfl, ← pc, ← same] at next
  have via := path.trans next
  obtain ⟨e, copy⟩ :=
    copied args entry (image.trace via) size pair.right (mem.symm ▸ first.last) low high
  exact ⟨e, ⟨z, via, copy⟩, copy.pc,
    ⟨live.after copy.kept, (copy.kept 8 (by decide)).trans clear⟩,
    copy.saved (mem.symm ▸ first.saved), first.frame.trans (mem ▸ copy.frame),
    copy.both (mem.symm ▸ first.zero) (payload (mem.symm ▸ first.last))
      (mem.symm ▸ first.first) pair.left.2⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Short
