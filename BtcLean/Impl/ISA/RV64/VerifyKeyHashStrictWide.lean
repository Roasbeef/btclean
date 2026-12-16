import BtcLean.Impl.ISA.RV64.VerifyKeyHashStrictTransfer

/-!
  # RV64 handles an oversized field before compact parsing

  The first INTEGER can leave an overflow marker for the second
  scan. The second comparison can also select the clearing block
  directly. Neither branch copies an oversized INTEGER.

  Checked claims:
  * Both width checks lead to the same clearing block, with a preserved frame.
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

/-- A wide first field skips its copy, sets register eight to one
and selects the right-hand scan with its original offset and length. -/
theorem leftWide {old : Nat → Word} {n : Nat}
    (mapped : Text.Mapped coreRV64ParseDerLaxBase coreRV64ParseDerLax m)
    (ex : TextAccess permissions coreRV64ParseDerLaxBase coreRV64ParseDerLax.size)
    (atByte : Cursor false r old q ptr n) (wide : 32 < n) (lt : n < 128)
    (next : old 23 ≠ 0)
    (access : DataAccess permissions.readable ptr 1) (head : readLE m ptr 1 ≠ 0) :
    CheckedArrives permissions ⟨site false, q, m⟩ (fun t =>
      t.pc = site true ∧ PairHeld r t.regs ∧ t.regs 8 = 1 ∧
      t.regs 22 = old 22 ∧ t.regs 23 = old 23 ∧ t.mem = m) := by
  obtain ⟨held, src, _, len, off, count⟩ := atByte
  rw [show site false = coreRV64ParseDerLaxBase + 284 from rfl]
  rv_window mapped ex
  rw [src]
  refine ⟨access, ?_⟩
  rw [ite_eq_left (bne_iff_ne.mpr head)]
  rv_window mapped ex
  rw [len, ite_eq_right (by simp [word]; omega)]
  rv_window mapped ex
  rw [count, ite_eq_left (bne_iff_ne.mpr next)]
  exact ⟨_, .refl, rfl, held, rfl, off, count, rfl⟩

/-- A wide second field selects the clearing block directly after
the measured byte load and comparison. -/
theorem rightWide {n : Nat}
    (mapped : Text.Mapped coreRV64ParseDerLaxBase coreRV64ParseDerLax m)
    (ex : TextAccess permissions coreRV64ParseDerLaxBase coreRV64ParseDerLax.size)
    (held : PairHeld r q) (src : q 9 + q 22 = ptr) (len : q 23 = word n)
    (wide : 32 < n) (lt : n < 128)
    (access : DataAccess permissions.readable ptr 1) (head : readLE m ptr 1 ≠ 0) :
    CheckedArrives permissions ⟨site true, q, m⟩ (fun t =>
      t.pc = coreRV64ParseDerLaxBase + 350 ∧ PairHeld r t.regs ∧ t.mem = m) := by
  rw [show site true = coreRV64ParseDerLaxBase + 332 from rfl]
  rv_window mapped ex
  rw [src]
  refine ⟨access, ?_⟩
  rw [ite_eq_right (mt beq_iff_eq.mp head)]
  rv_window mapped ex
  rw [len, ite_eq_right (by simp [word]; omega)]
  exact ⟨_, .refl, rfl, held, rfl⟩

/-- A fitting right field following a wide left field takes the
stored marker to the same clearing block after its copy. -/
theorem marked
    (mapped : Text.Mapped coreRV64ParseDerLaxBase coreRV64ParseDerLax m)
    (ex : TextAccess permissions coreRV64ParseDerLaxBase coreRV64ParseDerLax.size)
    (held : PairHeld r q) (flag : q 8 = 1) :
    CheckedArrives permissions ⟨coreRV64ParseDerLaxBase + 550, q, m⟩ (fun t =>
      t.pc = coreRV64ParseDerLaxBase + 350 ∧ PairHeld r t.regs ∧ t.mem = m) := by
  rv_window mapped ex
  rw [held.2.2.2.1]
  refine ⟨access (by decide), ?_⟩
  rw [flag, ite_eq_left (by decide)]
  exact ⟨_, .refl, rfl, held, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Strict
