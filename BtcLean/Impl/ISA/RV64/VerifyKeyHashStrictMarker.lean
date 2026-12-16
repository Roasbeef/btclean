import BtcLean.Impl.ISA.RV64.VerifyKeyHashStrictTransfer

/-!
  # RV64 preserves a prior overflow across the upper scan

  The caller checks register eight after the second copy.
  The significant length and pointer can change independently
  of that marker.

  Checked claims:
  * The sign-byte step and nonzero copy call preserve the full marker.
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

/-- A single sign byte advances the upper cursor, keeping the
first field's overflow marker at its previous value. -/
theorem advance {n : Nat}
    (mapped : Text.Mapped coreRV64ParseDerLaxBase coreRV64ParseDerLax m)
    (ex : TextAccess permissions coreRV64ParseDerLaxBase coreRV64ParseDerLax.size)
    (held : PairHeld r q) (src : q 9 + q 22 = ptr) (len : q 23 = word (n + 1))
    (pos : 0 < n) (lt : n < 128) (access : DataAccess permissions.readable ptr 1)
    (head : readLE m ptr 1 = 0) :
    CheckedArrives permissions ⟨coreRV64ParseDerLaxBase + 332, q, m⟩ (fun t =>
      t.pc = coreRV64ParseDerLaxBase + 332 ∧ PairHeld r t.regs ∧
      t.regs 8 = q 8 ∧ t.regs 9 + t.regs 22 = ptr + 1 ∧ t.regs 23 = word n ∧ t.mem = m) := by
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
  refine ⟨_, .refl, rfl, held, rfl, ?_, rfl, rfl⟩
  change q 9 + (q 22 + 1) = ptr + 1
  rw [← BitVec.add_assoc, src]

/-- The second fitting nonzero suffix reaches the copy stub with
the actual marker, even if the first INTEGER was too wide. -/
theorem rightCall {n : Nat}
    (mapped : Text.Mapped coreRV64ParseDerLaxBase coreRV64ParseDerLax m)
    (ex : TextAccess permissions coreRV64ParseDerLaxBase coreRV64ParseDerLax.size)
    (held : PairHeld r q) (src : q 9 + q 22 = ptr) (len : q 23 = word n)
    (fit : 0 < n ∧ n ≤ 32)
    (access : DataAccess permissions.readable ptr 1) (head : readLE m ptr 1 ≠ 0) :
    CheckedArrives permissions ⟨site true, q, m⟩ (fun t =>
      t.pc = coreRV64MemcpyPLTBase ∧ Args true ptr n t.regs ∧ PairHeld r t.regs ∧
      t.regs 8 = q 8 ∧ t.mem = m) := by
  rw [show site true = coreRV64ParseDerLaxBase + 332 from rfl]
  rv_window mapped ex
  rw [src]
  refine ⟨access, ?_⟩
  rw [ite_eq_right (mt beq_iff_eq.mp head)]
  rv_window mapped ex
  rw [len, ite_eq_left (by simp [word]; omega)]
  rv_window mapped ex
  rw [held.2.2.2.2, len]
  refine ⟨_, .refl, rfl, ⟨rfl, held.1.1, ?_, rfl, rfl⟩, held, rfl, rfl⟩
  change derInput - word n + 64 = derInput + 32 + word (32 - n)
  have add : word (32 - n) + word n = 32 := by
    rw [word, word, ← BitVec.ofNat_add, Nat.sub_add_cancel fit.2]
    rfl
  rw [show (64 : Word) = 32 + 32 from rfl, ← add]
  abel

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Strict
