import BtcLean.Impl.Btcd.RiscV.Machine

/-!
  # Fields of 32 bits that the code copies

  Go loads a field of 32 bits, with or without its sign, and stores its low half.

  Checked claims:
  * `word_word`: a field that was loaded without its sign keeps its value.
  * `signed_word`: a field that was loaded with its sign keeps its bits.
-/

namespace BtcLean.Impl.ISA.RV64.Go

/-- A stored 32-bit field has its value. -/
theorem word_word (x : UInt32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 x.toNat >>> 0)) =
      BitVec.ofNat 64 x.toNat := by
  have := x.toNat_lt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- A stored signed 32-bit field has its bits. -/
theorem signed_word (x : UInt32) :
    BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 x.toNat)) >>> 0)) =
      BitVec.ofNat 64 x.toNat := by
  have : BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 x.toNat))) =
      BitVec.setWidth 32 (BitVec.ofNat 64 x.toNat) := by
    refine BitVec.eq_of_getLsbD_eq fun i lt => ?_
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, lt, decide_true, Bool.true_and,
      ite_true, show i < 64 by omega]
  rw [BitVec.ushiftRight_zero, this]
  exact word_word x

end BtcLean.Impl.ISA.RV64.Go
