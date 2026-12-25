import BtcLean.Impl.ISA.Core.Bip341.Modes
import BtcLean.Impl.ISA.X86.Flags

/-!
  # Hash type tests in x86-64 SignatureHashSchnorr

  The code compares only the low byte of the register that holds the hash
  type. The upper bytes of the argument have no effect.

  Checked claims:
  * The two range tests accept exactly the hash types that BIP341 defines.
  * The slot for the output type holds the value from the RV64 proof.
-/

namespace BtcLean.Impl.ISA.X86.SchnorrHash

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Script.Sighash.Taproot
open Core.Bip341

variable {x y w : Word} {kind : UInt8}

private theorem all {P : UInt8 → Prop} (h : ∀ n : Fin 256, P (UInt8.ofNat n)) (kind : UInt8) :
    P kind := by
  have := h ⟨kind.toNat, kind.toNat_lt⟩
  rwa [UInt8.ofNat_toNat] at this

/-- A shift to the top byte keeps only the low byte. -/
theorem shift_low (h : x.truncate 8 = y.truncate 8) : x <<< 56 = y <<< 56 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have bit := congrArg (fun v => v.getLsbD (i - 56)) h
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth] at bit
  simp only [BitVec.getLsbD_shiftLeft]
  by_cases low : i < 56
  · simp [low]
  · simpa [low, hi, show i - 56 < 8 by omega] using bit

/-- The low byte of a wide byte. -/
theorem wide_byte (kind : UInt8) : (wide kind).truncate 8 = kind.toBitVec := by
  rw [wide, BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
    BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]

/-- The test for DEFAULT. -/
theorem zero_test (kind : UInt8) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 kind.toBitVec)) == 0) =
      (kind == 0) :=
  all (P := fun k => (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64
    k.toBitVec)) == 0) = (k == 0)) (by decide +kernel) kind

/-- The first range test. -/
theorem small_test (h : w.truncate 8 = kind.toBitVec) :
    (decide ((w <<< 56).toNat < ((3 : Word) <<< 56).toNat) || w <<< 56 == (3 : Word) <<< 56) =
      decide (kind ≤ 3) := by
  rw [shift_low (h.trans (wide_byte kind).symm)]
  exact all (P := fun k => (decide ((wide k <<< 56).toNat < ((3 : Word) <<< 56).toNat) ||
    wide k <<< 56 == (3 : Word) <<< 56) = decide (k ≤ 3)) (by decide +kernel) kind

/-- The second range test rejects. -/
theorem high_test (h : w.truncate 8 = kind.toBitVec) (large : ¬kind ≤ 3) {v : Word}
    (sum : v.truncate 8 = (w + 127).truncate 8) :
    (!(decide ((v <<< 56).toNat < ((2 : Word) <<< 56).toNat) || v <<< 56 == (2 : Word) <<< 56)) =
      !isValidHashType kind := by
  have same : v.truncate 8 = (wide kind + 127).truncate 8 := by
    rw [sum, BitVec.truncate_eq_setWidth, BitVec.truncate_eq_setWidth,
      BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
    exact congrArg (· + _) (h.trans (wide_byte kind).symm)
  rw [shift_low same]
  revert large
  exact all (P := fun k => ¬k ≤ 3 → (!(decide (((wide k + 127) <<< 56).toNat <
    ((2 : Word) <<< 56).toNat) || (wide k + 127) <<< 56 == (2 : Word) <<< 56)) =
      !isValidHashType k) (by decide +kernel) kind

/-- The first range test accepts only defined hash types. -/
theorem small_valid (kind : UInt8) : kind ≤ 3 → isValidHashType kind = true :=
  all (P := fun k => k ≤ 3 → isValidHashType k = true) (by decide +kernel) kind

/-- A register keeps its low byte when only its low half is copied. -/
theorem low_half (x : Word) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 x)).truncate 8 = x.truncate 8 := by
  simp only [BitVec.truncate_eq_setWidth]
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_setWidth_of_le _ (by decide)]

/-- The output type in its slot. -/
theorem scope_slot (h : w.truncate 8 = kind.toBitVec) (some : kind ≠ 0) {v : Word}
    (low : v.truncate 8 = (w &&& 3).truncate 8) :
    (v.truncate 8).zeroExtend 64 = scope kind := by
  rw [low, BitVec.truncate_eq_setWidth, BitVec.setWidth_and]
  change BitVec.zeroExtend 64 (w.truncate 8 &&& _) = _
  rw [h]
  revert some
  exact all (P := fun k => k ≠ 0 → BitVec.zeroExtend 64 (k.toBitVec &&& 3#8) = scope k)
    (by decide +kernel) kind

/-- The code compares a slot byte in the top byte of a word. -/
theorem scope_shift (kind : UInt8) :
    (scope kind <<< 56 == BitVec.zeroExtend 64 (1 : BitVec 8) <<< 56) = (scope kind == 1) ∧
      (scope kind <<< 56 == BitVec.zeroExtend 64 (3 : BitVec 8) <<< 56) = (scope kind == 3) :=
  all (P := fun k => (scope k <<< 56 == BitVec.zeroExtend 64 (1 : BitVec 8) <<< 56) =
    (scope k == 1) ∧ (scope k <<< 56 == BitVec.zeroExtend 64 (3 : BitVec 8) <<< 56) =
      (scope k == 3)) (by decide +kernel) kind

/-- The sign bit of the hash type byte is ANYONECANPAY. -/
theorem sign_test (kind : UInt8) :
    decide ((BitVec.truncate 32 (BitVec.signExtend 64 kind.toBitVec)).toInt < 0) =
      anyoneCanPay kind :=
  all (P := fun k => decide ((BitVec.truncate 32 (BitVec.signExtend 64 k.toBitVec)).toInt < 0) =
    anyoneCanPay k) (by decide +kernel) kind

/-- The later test compares the stored byte with zero. -/
theorem sign_shift (kind : UInt8) :
    decide ((wide kind <<< 56 - BitVec.zeroExtend 64 (0 : BitVec 8) <<< 56).toInt < 0) =
      anyoneCanPay kind :=
  all (P := fun k => decide ((wide k <<< 56 - BitVec.zeroExtend 64 (0 : BitVec 8) <<< 56).toInt <
    0) = anyoneCanPay k) (by decide +kernel) kind

end BtcLean.Impl.ISA.X86.SchnorrHash
