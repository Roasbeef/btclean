import BtcLean.Impl.ISA.RV64.VerifyKeyHashShortFields

/-!
  # The RV64 sequence and first variable-length header

  The short sequence length and INTEGER length have a clear sign bit.
  The linked length comparisons therefore select the direct form.

  Checked claims:
  * The first payload starts at four and uses the measured size.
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


/-- The two 32-bit shifts used by the RV64 parser treat any
short-form length as a nonnegative signed byte. -/
theorem nonnegative {n : Nat} (lt : n < 128) :
    let x := word n
    let v := (((x.truncate 32) <<< 24).signExtend 64).truncate 32
    ¬decide (((v.sshiftRight 24).signExtend 64).toInt < (0 : Word).toInt) = true := by
  have all : ∀ j : Fin 128,
      let x := word j.val
      let v := (((x.truncate 32) <<< 24).signExtend 64).truncate 32
      ¬decide (((v.sshiftRight 24).signExtend 64).toInt < (0 : Word).toInt) = true := by
    decide +kernel
  exact all ⟨n, lt⟩

/-- The short headers lead to the bounds test for the first INTEGER
with both the original total length and the measured payload length. -/
theorem first
    (mapped : Text.Mapped coreRV64ParseDerLaxBase coreRV64ParseDerLax m)
    (ex : TextAccess permissions coreRV64ParseDerLaxBase coreRV64ParseDerLax.size)
    (held : PairHeld r q) (fit : 4 + left.length + right.length < 128)
    (len : q 8 = word (6 + left.length + right.length)) (fields : Fields m left right) :
    CheckedArrives permissions ⟨coreRV64ParseDerLaxBase + 82, q, m⟩ (fun t =>
      t.pc = coreRV64ParseDerLaxBase + 218 ∧ PairHeld r t.regs ∧
      t.regs 8 = word (6 + left.length + right.length) ∧ t.regs 12 = word left.length ∧
      t.regs 15 = 4 ∧ t.mem = m) := by
  obtain ⟨tag, width, integer, count, _⟩ := fields
  have src := held.2.1
  rv_window mapped ex
  rw [len, ite_eq_right (by
    intro eq
    have val := congrArg BitVec.toNat (beq_iff_eq.mp eq)
    simp [word] at val
    omega)]
  rv_window mapped ex
  rw [src, tag]
  refine ⟨pairAccess (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  rv_window mapped ex
  rw [len, ite_eq_right (by
    intro eq
    have val := congrArg BitVec.toNat (beq_iff_eq.mp eq)
    simp [word] at val
    omega)]
  rv_window mapped ex
  rw [src, width]
  refine ⟨pairAccess (by decide), ?_⟩
  rw [ite_eq_right (nonnegative fit)]
  rv_window mapped ex
  rw [len, ite_eq_right (by
    intro eq
    have val := congrArg BitVec.toNat (beq_iff_eq.mp eq)
    simp [word] at val
    omega)]
  rv_window mapped ex
  erw [src, integer]
  refine ⟨pairAccess (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_window mapped ex
  rw [len, ite_eq_right (by
    intro eq
    have val := congrArg BitVec.toNat (beq_iff_eq.mp eq)
    simp [word] at val
    omega)]
  rv_window mapped ex
  erw [src, count]
  refine ⟨pairAccess (by decide), ?_⟩
  rw [ite_eq_right (nonnegative (by omega))]
  rv_window mapped ex
  rw [len, ite_eq_right (by
    rw [BitVec.toNat_sub_of_le (by change (4 : Word).toNat ≤ _; simp [word]; omega)]
    simp [word]
    omega)]
  exact ⟨_, .refl, rfl, held, len, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Short
