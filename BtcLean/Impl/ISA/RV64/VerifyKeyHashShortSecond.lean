import BtcLean.Impl.ISA.RV64.VerifyKeyHashShortFirst

/-!
  # Locating the second RV64 INTEGER

  The measured first length fixes the address of the next tag and
  length. The complete right payload ends at the end of the input.

  Checked claims:
  * The checked bounds and length tests reach the first zero scan.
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


/-- The parser reaches the zero scan with the original first pointer,
both measured lengths and the offset of the second payload. -/
theorem second
    (mapped : Text.Mapped coreRV64ParseDerLaxBase coreRV64ParseDerLax m)
    (ex : TextAccess permissions coreRV64ParseDerLaxBase coreRV64ParseDerLax.size)
    (held : PairHeld r q) (fit : 4 + left.length + right.length < 128)
    (pos : 0 < left.length) (len : q 8 = word (6 + left.length + right.length))
    (first : q 12 = word left.length) (off : q 15 = 4) (fields : Fields m left right) :
    CheckedArrives permissions ⟨coreRV64ParseDerLaxBase + 218, q, m⟩ (fun t =>
      t.pc = coreRV64ParseDerLaxBase + 284 ∧ PairHeld r t.regs ∧
      t.regs 11 = signatureBuffer + 4 ∧ t.regs 9 + t.regs 15 = t.regs 11 ∧
      t.regs 12 = word left.length ∧
      t.regs 22 = word (6 + left.length) ∧ t.regs 23 = word right.length ∧ t.mem = m) := by
  obtain ⟨_, _, _, _, tag, count, _⟩ := fields
  have src := held.2.1
  rv_window mapped ex
  rw [len, first, off, ite_eq_right (by
    intro eq
    have val := congrArg BitVec.toNat (beq_iff_eq.mp eq)
    simp [word] at val
    omega)]
  rv_window mapped ex
  rw [src, BitVec.add_comm (word left.length) 4, ← BitVec.add_assoc, tag]
  refine ⟨pairAccess (by simp [word, signatureBuffer]; omega), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_window mapped ex
  rw [len, ite_eq_right (by
    intro eq
    have val := congrArg BitVec.toNat (beq_iff_eq.mp eq)
    simp [word] at val
    omega)]
  rv_window mapped ex
  have atCount : 4 + (word left.length + (1 + signatureBuffer)) =
      signatureBuffer + 4 + word left.length + 1 := by ac_rfl
  rw [src, atCount, count]
  refine ⟨pairAccess (by simp [word, signatureBuffer]; omega), ?_⟩
  rw [ite_eq_right (nonnegative (by omega))]
  rv_window mapped ex
  have offset : 4 + (word left.length + 2) = word (6 + left.length) := by
    rw [word, word, BitVec.ofNat_add]
    change _ = (4 + 2 : Word) + _
    ac_rfl
  have remaining : word (6 + left.length + right.length) - (4 + (word left.length + 2)) =
      word right.length := by
    rw [offset, word, BitVec.ofNat_add]
    exact add_sub_cancel_left _ _
  rw [len, remaining, ite_eq_left (by simp)]
  rv_window mapped ex
  have nonzero : word left.length ≠ 0 := by
    intro eq
    have val := congrArg BitVec.toNat eq
    simp [word] at val
    omega
  rw [first, ite_eq_left (bne_iff_ne.mpr nonzero)]
  exact ⟨_, .refl, rfl, held, by rw [src, off]; rfl, rfl, first, offset, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Short
