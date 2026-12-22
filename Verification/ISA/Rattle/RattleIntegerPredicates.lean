import BtcLean.Impl.ISA.Direct
import RattleIntegerFlags

/-!
  # The byte and length predicates observed by the linked branches

  The linked code decides whether the first byte is zero and whether
  bit seven is set. The width changes made by the small interpreter
  are included in each statement.

  Checked claims:
  * The mask and zero tests agree with ordinary unsigned byte values.
  * The signed length comparison treats every one-byte size exactly.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072
set_option maxHeartbeats 1000000

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Tokenizer (word word_signed)

variable {p : RV64.Permissions} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}

/-- The nonzero mask result selects bytes at least 128. -/
theorem mask_nonzero : ∀ x : Byte,
    (!(((((x.zeroExtend 64).truncate 8 &&& -128).signExtend 64).truncate 32).zeroExtend 64 == 0)) =
      true ↔ ¬ x.toNat < 128 := by
  decide +kernel

/-- Testing a byte against itself checks the whole byte for zero. -/
theorem byte_nonzero : ∀ x : Byte,
    (!(((((x.zeroExtend 64).truncate 8).signExtend 64).truncate 32).zeroExtend 64 == 0)) =
      true ↔ x.toNat ≠ 0 := by
  decide +kernel

/-- A register byte differs from the INTEGER tag exactly when its
unsigned value differs from two. -/
theorem wrong_tag : ∀ x : Byte,
    (!(x.zeroExtend 64 <<< 56 == (2 : Byte).zeroExtend 64 <<< 56)) =
      true ↔ x.toNat ≠ 2 := by
  decide +kernel

/-- A one-byte length is zero exactly when its machine word is zero. -/
theorem word_zero {i : Nat} (byte : i < 256) : (word i == 0) = true ↔ i = 0 := by
  rw [beq_iff_eq, ← BitVec.toNat_inj, word, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
  rfl

/-- A one-byte length at most one passes the signed comparison to one. -/
theorem word_one {i : Nat} (byte : i < 256) :
    decide ((word i).toInt ≤ (1 : Word).toInt) = true ↔ i ≤ 1 := by
  rw [decide_eq_true_eq, word_signed (by omega), show (1 : Word).toInt = 1 by rfl]
  omega

#assert_axioms mask_nonzero
#assert_axioms byte_nonzero
#assert_axioms wrong_tag
#assert_axioms word_zero
#assert_axioms word_one

end BtcLean.Impl.ISA.X86.Rattle
