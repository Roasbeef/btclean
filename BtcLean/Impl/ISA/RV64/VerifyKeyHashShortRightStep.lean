import BtcLean.Impl.ISA.RV64.VerifyKeyHashShortLeftStep

/-!
  # One leading zero in the second RV64 INTEGER

  The surviving second operand supplies the cursor and the count.
  Each zero leaves at least one significant byte in the field.

  Checked claims:
  * One iteration advances the saved offset and decrements the count.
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


/-- A positive second length starts the right scan with a clear overflow flag. -/
theorem rightStart {n : Nat}
    (mapped : Text.Mapped coreRV64ParseDerLaxBase coreRV64ParseDerLax m)
    (ex : TextAccess permissions coreRV64ParseDerLaxBase coreRV64ParseDerLax.size)
    (held : PairHeld r q) (len : q 23 = word n)
    (pos : 0 < n) (lt : n < 128) :
    CheckedArrives permissions ⟨coreRV64ParseDerLaxBase + 316, q, m⟩ (fun t =>
      t.pc = coreRV64ParseDerLaxBase + 332 ∧ PairHeld r t.regs ∧
      t.regs 8 = 0 ∧ t.regs 22 = q 22 ∧ t.regs 23 = word n ∧ t.mem = m) := by
  have nz : word n ≠ 0 := by
    intro eq
    have val := congrArg BitVec.toNat eq
    simp [word] at val
    omega
  rv_window mapped ex
  rw [len, ite_eq_left (bne_iff_ne.mpr nz)]
  exact ⟨_, .refl, rfl, held, rfl, rfl, len, rfl⟩

/-- A zero in the second INTEGER advances its offset by one and
reduces the remaining length without changing the source bytes. -/
theorem rightStep {n : Nat}
    (mapped : Text.Mapped coreRV64ParseDerLaxBase coreRV64ParseDerLax m)
    (ex : TextAccess permissions coreRV64ParseDerLaxBase coreRV64ParseDerLax.size)
    (held : PairHeld r q) (flag : q 8 = 0) (src : q 9 + q 22 = ptr) (len : q 23 = word (n + 1))
    (pos : 0 < n) (lt : n < 128) (access : DataAccess permissions.readable ptr 1)
    (head : readLE m ptr 1 = 0) :
    CheckedArrives permissions ⟨coreRV64ParseDerLaxBase + 332, q, m⟩ (fun t =>
      t.pc = coreRV64ParseDerLaxBase + 332 ∧ PairHeld r t.regs ∧
      t.regs 8 = 0 ∧ t.regs 9 + t.regs 22 = ptr + 1 ∧ t.regs 23 = word n ∧ t.mem = m) := by
  rv_window mapped ex
  rw [src, head]
  refine ⟨access, ?_⟩
  rw [ite_eq_left (by decide)]
  rv_window mapped ex
  have sub : word (n + 1) + -1 = word n := by
    rw [word, BitVec.ofNat_add, BitVec.add_assoc]
    exact BitVec.add_zero _
  have nz : word n ≠ 0 := by
    intro eq
    have val := congrArg BitVec.toNat eq
    simp [word] at val
    omega
  rw [len, sub, ite_eq_right (mt beq_iff_eq.mp nz)]
  refine ⟨_, .refl, rfl, held, flag, ?_, rfl, rfl⟩
  change q 9 + (q 22 + 1) = ptr + 1
  rw [← BitVec.add_assoc, src]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Short
