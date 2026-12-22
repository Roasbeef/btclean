import RattleEffects

/-!
  # Observable flags of a byte comparison

  The small interpreter shifts each byte to the top of a word.
  Rattle performs a subtraction directly on bytes. Shifting commutes
  with subtraction and preserves the sign and zero tests.

  Checked claims:
  * Every condition tracked after a shifted word comparison agrees
    with Rattle's flags for the original byte operands.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 16384
set_option maxHeartbeats 180000

private def high (x : Byte) : Word := x.zeroExtend 64 <<< 56

private theorem high_sub (x y : Byte) : high x - high y = high (x - y) := by
  apply BitVec.eq_of_toNat_eq
  simp [high, BitVec.toNat_sub, BitVec.zeroExtend, Nat.shiftLeft_eq]
  omega

private theorem high_sign (x : Byte) : (high x)[63] = x[7] := by
  simp [high, BitVec.zeroExtend]

private theorem high_zero (x : Byte) : (high x == 0#64) = (x == 0#8) := by
  apply Bool.eq_iff_iff.mpr
  simp [high, ← BitVec.toNat_inj, BitVec.zeroExtend, Nat.shiftLeft_eq]
  omega

private theorem agree {f g : _root_.X86.Flags} {a b : Word}
    (cf : f.cf = g.cf) (sf : f.sf = g.sf) (ofl : f.of = g.of) (zf : f.zf = g.zf)
    (same : SameFlags (.compare true a b) f) : SameFlags (.compare true a b) g := by
  intro c take h
  have test := same c take h
  cases c <;> simp only [Flags.test, Encode.condCode] at h <;>
    first | contradiction | (simp only [Cond.holds, cf, sf, ofl, zf] at test ⊢; exact test)

/-- Rattle's byte comparison yields each branch decision observed
by comparing the same bytes in bits 56 through 63 of two words. -/
theorem byte_compare (x y : Byte) (f : _root_.X86.Flags) :
    SameFlags (.compare true (x.zeroExtend 64 <<< 56) (y.zeroExtend 64 <<< 56))
      (compareFlags x y f) := by
  have all :
      (compareFlags (high x) (high y) f).cf = (compareFlags x y f).cf ∧
      (compareFlags (high x) (high y) f).sf = (compareFlags x y f).sf ∧
      (compareFlags (high x) (high y) f).of = (compareFlags x y f).of ∧
      (compareFlags (high x) (high y) f).zf = (compareFlags x y f).zf := by
    simp [compareFlags, subFlags, resultFlags, Bits.msb, Bits.bit, high_sub, high_zero, high_sign]
  obtain ⟨cf, sf, ofl, zf⟩ := all
  refine agree cf sf ofl zf ?_
  intro c take h
  exact compare_test true (high x) (high y) f c take h

#assert_axioms byte_compare

end BtcLean.Impl.ISA.X86.Rattle
