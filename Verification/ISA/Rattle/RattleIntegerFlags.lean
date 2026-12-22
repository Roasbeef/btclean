import RattleByteFlags
import RattleObservations

/-!
  # Logical flags for byte and machine-word operands

  The small interpreter sign extends each byte result and observes
  it as a 32-bit logical operation. Rattle records the original byte's
  flags. Both retain the same zero and sign, irrespective of AF.

  Checked claims:
  * Every defined test agrees for the byte and word logical results.
  * Shifting a register to compare its low byte discards all other bits.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- Reading a full register then retaining its top-aligned low byte
is equivalent to first truncating the register to one byte. -/
theorem high_low_byte (x : Word) :
    (x <<< 56) = ((x.truncate 8).zeroExtend 64 <<< 56) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.zeroExtend, Nat.shiftLeft_eq]
  omega

/-- Sign-extending the byte to btclean's logical result retains
the same zero and sign tests as Rattle's native byte operation. -/
theorem logic_byte (x : Byte) (f : _root_.X86.Flags) (cf : f.cf = false)
    (zf : f.zf = (x == 0)) (sf : f.sf = Bits.msb x) (ofl : f.of = false) :
    SameFlags (.logic false (x.signExtend 64)) f := by
  refine logic_flags _ _ cf ?_ ?_ ofl
  · rw [zf]
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, beq_iff_eq]
    constructor
    · rintro rfl
      rfl
    intro eq
    have low : ((x.signExtend 64).truncate 32).truncate 8 = x := by
      ext i hi
      simp [BitVec.getElem_signExtend, hi, show i < 64 by omega]
    rw [eq] at low
    exact low.symm
  · rw [sf]
    simp [Bits.msb, Bits.bit, BitVec.getElem_signExtend, BitVec.msb_eq_getLsbD_last]

/-- A full-width TEST instruction agrees on every defined flag
predicate irrespective of the auxiliary flag. -/
theorem logic_word (x : Word) (f : _root_.X86.Flags) (cf : f.cf = false)
    (zf : f.zf = (x == 0)) (sf : f.sf = Bits.msb x) (ofl : f.of = false) :
    SameFlags (.logic true x) f := by
  have sign : f.sf = decide (signedValue true x < 0) := by
    change f.sf = decide (x.toInt < 0)
    rw [← BitVec.msb_eq_toInt, BitVec.msb_eq_getLsbD_last]
    exact sf
  have z : f.zf = decide (signedValue true x = 0) := by
    rw [zf]
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq]
    change _ ↔ x.toInt = (0#64).toInt
    rw [BitVec.toInt_inj]
    rfl
  have resized : (resize true x == 0) = decide (signedValue true x = 0) := zf.symm.trans z
  intro c take step
  cases c <;>
    simp only [Flags.test, Flags.below, Flags.zero, Flags.sign, Encode.condCode,
      Option.map_some, bind, Option.bind, pure, Option.some.injEq, resized] at step <;>
    first | contradiction | (subst take; simp only [Cond.holds, cf, ofl, z, sign])
  all_goals
    apply Bool.eq_iff_iff.mpr
    simp <;> omega

#assert_axioms high_low_byte
#assert_axioms logic_byte
#assert_axioms logic_word

end BtcLean.Impl.ISA.X86.Rattle
