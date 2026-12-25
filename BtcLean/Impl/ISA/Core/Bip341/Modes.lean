import BtcLean.Impl.Btcd.RiscV.Machine
import BtcLean.Script.Sighash.Taproot

/-!
  # The hash type tests of Core's Taproot signature hash

  The compiled code tests the hash type byte in a register. It keeps the
  output type, with DEFAULT read as ALL, in a local slot.

  Checked claims:
  * The range tests accept exactly the hash types that BIP341 defines.
  * The slot and the sign bit give the decisions of the reference.
-/

namespace BtcLean.Impl.ISA.Core.Bip341

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Script.Sighash.Taproot

/-- The hash type byte in a register. -/
abbrev wide (kind : UInt8) : Word := kind.toBitVec.zeroExtend 64

/-- The output type in the local slot. -/
def scope (kind : UInt8) : Word := if kind = 0 then 1 else wide kind &&& 3

variable {kind : UInt8}

private theorem all {P : UInt8 → Prop} (h : ∀ n : Fin 256, P (UInt8.ofNat n)) (kind : UInt8) :
    P kind := by
  have := h ⟨kind.toNat, kind.toNat_lt⟩
  rwa [UInt8.ofNat_toNat] at this

/-- The register is zero only for DEFAULT. -/
theorem wide_zero (kind : UInt8) : (wide kind == 0) = (kind == 0) :=
  all (P := fun k => (wide k == 0) = (k == 0)) (by decide +kernel) kind

/-- The low byte of the register is the hash type. -/
theorem wide_low (kind : UInt8) : UInt8.ofBitVec ((wide kind).truncate 8) = kind := by
  rw [wide, BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
    BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]

/-- The upper range test of the RV64 code. -/
def high (kind : UInt8) : Word :=
  BitVec.signExtend 64 (BitVec.truncate 32 (wide kind + 127)) &&& 255

/-- A defined hash type passes one of the two range tests. -/
theorem accepted (kind : UInt8) : isValidHashType kind = true →
    (wide kind).toNat ≤ BitVec.toNat (3 : Word) ∨ ¬BitVec.toNat (2 : Word) < (high kind).toNat :=
  all (P := fun k => isValidHashType k = true →
    (wide k).toNat ≤ BitVec.toNat (3 : Word) ∨ ¬BitVec.toNat (2 : Word) < (high k).toNat)
    (by decide +kernel) kind

/-- Every other byte fails both range tests. -/
theorem rejected (kind : UInt8) : isValidHashType kind = false →
    kind ≠ 0 ∧ ¬(wide kind).toNat ≤ BitVec.toNat (3 : Word) ∧
      BitVec.toNat (2 : Word) < (high kind).toNat :=
  all (P := fun k => isValidHashType k = false →
    k ≠ 0 ∧ ¬(wide k).toNat ≤ BitVec.toNat (3 : Word) ∧ BitVec.toNat (2 : Word) < (high k).toNat)
    (by decide +kernel) kind

/-- The slot is one exactly if the message commits to every output. -/
theorem scope_one (kind : UInt8) : isValidHashType kind = true →
    (scope kind == 1) = !(isNone kind || isSingle kind) :=
  all (P := fun k => isValidHashType k = true →
    (scope k == 1) = !(isNone k || isSingle k)) (by decide +kernel) kind

/-- The slot is three exactly for SINGLE. -/
theorem scope_three (kind : UInt8) : (scope kind == 3) = isSingle kind :=
  all (P := fun k => (scope k == 3) = isSingle k) (by decide +kernel) kind

/-- The sign extension of the byte in the RV64 code. -/
def signs (kind : UInt8) : Word :=
  BitVec.signExtend 64
    ((BitVec.truncate 32 (BitVec.signExtend 64 (BitVec.truncate 32 (wide kind) <<< 24))).sshiftRight
      24)

/-- The code computes it from the byte. -/
theorem signs_eq (kind : UInt8) : BitVec.signExtend 64 ((BitVec.truncate 32
    (BitVec.signExtend 64 (BitVec.truncate 32 (wide kind) <<< 24))).sshiftRight 24) =
      signs kind := rfl

/-- Its sign bit is ANYONECANPAY. -/
theorem signs_any (kind : UInt8) :
    decide (BitVec.toInt (0 : Word) ≤ (signs kind).toInt) = !anyoneCanPay kind :=
  all (P := fun k => decide (BitVec.toInt (0 : Word) ≤ (signs k).toInt) = !anyoneCanPay k)
    (by decide +kernel) kind

/-- The opposite test of the sign bit. -/
theorem signs_under (kind : UInt8) :
    decide ((signs kind).toInt < BitVec.toInt (0 : Word)) = anyoneCanPay kind :=
  all (P := fun k => decide ((signs k).toInt < BitVec.toInt (0 : Word)) = anyoneCanPay k)
    (by decide +kernel) kind

end BtcLean.Impl.ISA.Core.Bip341
