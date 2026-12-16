import BtcLean.Impl.ISA.RV64.VerifyKeyHashShortSecond
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubScalar

/-!
  # One leading zero in the first RV64 INTEGER

  The loop can continue after the zero because at least one
  significant byte remains. The second field stays live.

  Checked claims:
  * One iteration advances the source and decrements the remaining size.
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


/-- A zero byte increments the left source by one and decrements
the remaining count without changing the second field or memory. -/
theorem leftStep {n : Nat}
    (mapped : Text.Mapped coreRV64ParseDerLaxBase coreRV64ParseDerLax m)
    (ex : TextAccess permissions coreRV64ParseDerLaxBase coreRV64ParseDerLax.size)
    (held : PairHeld r q) (src : q 11 = ptr) (offset : q 9 + q 15 = q 11)
    (len : q 12 = word (n + 1))
    (pos : 0 < n) (lt : n < 128) (access : DataAccess permissions.readable ptr 1)
    (head : readLE m ptr 1 = 0) :
    CheckedArrives permissions ⟨coreRV64ParseDerLaxBase + 284, q, m⟩ (fun t =>
      t.pc = coreRV64ParseDerLaxBase + 284 ∧ PairHeld r t.regs ∧
      t.regs 11 = ptr + 1 ∧ t.regs 9 + t.regs 15 = t.regs 11 ∧
      t.regs 12 = word n ∧ t.regs 22 = q 22 ∧
      t.regs 23 = q 23 ∧ t.mem = m) := by
  rv_window mapped ex
  rw [src, head]
  refine ⟨access, ?_⟩
  rw [ite_eq_right (by decide)]
  rv_window mapped ex
  have sub : word (n + 1) + -1 = word n := by
    rw [word, BitVec.ofNat_add, BitVec.add_assoc]
    exact BitVec.add_zero _
  have nz : word n ≠ 0 := by
    intro eq
    have val := congrArg BitVec.toNat eq
    simp [word] at val
    omega
  rw [len, sub, ite_eq_left (bne_iff_ne.mpr nz)]
  refine ⟨_, .refl, rfl, held, ?_, rfl, rfl, rfl, rfl, rfl⟩
  change q 9 + (q 15 + 1) = ptr + 1
  rw [← BitVec.add_assoc, offset, src]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Short
