import BtcLean.Impl.ISA.RV64.VerifyKeyHashShortLeftCall

/-!
  # The second variable-width RV64 copy request

  The second input follows the measured source offset.
  The destination ends at the upper limit of the temporary array.

  Checked claims:
  * The call receives the second pointer, remaining count and saved link.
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


/-- The first nonzero byte selects the copy branch for lengths
through 32 and sets the right-aligned destination and source. -/
theorem rightCall {old : Nat → Word} {n : Nat}
    (mapped : Text.Mapped coreRV64ParseDerLaxBase coreRV64ParseDerLax m)
    (ex : TextAccess permissions coreRV64ParseDerLaxBase coreRV64ParseDerLax.size)
    (atByte : Cursor true r old q ptr n) (fit : 0 < n ∧ n ≤ 32)
    (access : DataAccess permissions.readable ptr 1) (head : readLE m ptr 1 ≠ 0) :
    CheckedArrives permissions ⟨site true, q, m⟩ (fun t =>
      t.pc = coreRV64MemcpyPLTBase ∧ Args true ptr n t.regs ∧ PairHeld r t.regs ∧
      t.regs 8 = 0 ∧ t.mem = m) := by
  obtain ⟨held, flag, src, len⟩ := atByte
  rw [show site true = coreRV64ParseDerLaxBase + 332 from rfl]
  rv_window mapped ex
  rw [src]
  refine ⟨access, ?_⟩
  rw [ite_eq_right (mt beq_iff_eq.mp head)]
  rv_window mapped ex
  rw [len, ite_eq_left (by simp [word]; omega)]
  rv_window mapped ex
  rw [held.2.2.2.2, len]
  refine ⟨_, .refl, rfl, ⟨rfl, held.1.1, ?_, rfl, rfl⟩, held, flag, rfl⟩
  change derInput - word n + 64 = derInput + 32 + word (32 - n)
  have add : word (32 - n) + word n = 32 := by
    rw [word, word, ← BitVec.ofNat_add, Nat.sub_add_cancel fit.2]
    rfl
  rw [show (64 : Word) = 32 + 32 from rfl, ← add]
  abel

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Short
