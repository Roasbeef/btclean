import BtcLean.Impl.ISA.Spend.SigningCopy
import BtcLean.Script.Sighash.Common

/-!
  # The base type of a legacy hash type

  calcSignatureHash masks the hash type with 31 and compares the result with
  SIGHASH_NONE and SIGHASH_SINGLE.

  Checked claims:
  * The base type word is two exactly for SIGHASH_NONE and three exactly for
    SIGHASH_SINGLE.
  * The two base types exclude each other.
-/

namespace BtcLean.Impl.ISA.Spend.Signing

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Script.Sighash

/-- The number of outputs that the hash type keeps. -/
def keptOutputs (c : Copy) (i : Nat) (method : UInt8) : Nat :=
  if isNone method.toUInt32 then 0 else if isSingle method.toUInt32 then i + 1 else c.numOut

/-- The mode word is two exactly for SIGHASH_NONE. -/
theorem mode_none (method : UInt8) :
    method.toBitVec.zeroExtend 64 &&& 31 = (2 : Word) ↔ isNone method.toUInt32 = true := by
  simp only [isNone, baseType, beq_iff_eq, ← UInt32.toBitVec_inj, UInt32.toBitVec_and,
    UInt8.toBitVec_toUInt32]
  bv_decide

/-- The mode word is three exactly for SIGHASH_SINGLE. -/
theorem mode_single (method : UInt8) :
    method.toBitVec.zeroExtend 64 &&& 31 = (3 : Word) ↔ isSingle method.toUInt32 = true := by
  simp only [isSingle, baseType, beq_iff_eq, ← UInt32.toBitVec_inj, UInt32.toBitVec_and,
    UInt8.toBitVec_toUInt32]
  bv_decide

/-- The two base types exclude each other. -/
theorem none_single (method : UInt8) (none : isNone method.toUInt32 = true) :
    isSingle method.toUInt32 = false := by
  simp only [isNone, isSingle, beq_iff_eq, beq_eq_false_iff_ne] at none ⊢
  rw [none]
  decide

end BtcLean.Impl.ISA.Spend.Signing
