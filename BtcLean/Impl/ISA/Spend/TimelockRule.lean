import BtcLean.Script.Spend.Checker

/-!
  # The timelock checks as conditions on machine numbers

  Checked claims:
  * `checkLockTime` and `checkSequence` depend only on the version, the lock
    time and the sequence of the input.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script

set_option maxRecDepth 65536

/-- The answer of CheckLockTime for the transaction's lock time, the input's
sequence and the operand. -/
def lockTimeAnswer (lock sequence : BitVec 32) (v : Int) : Bool :=
  (decide (lock.toNat ≤ 499999999) == decide (v ≤ 499999999)) && decide (v ≤ lock.toNat) &&
    sequence != 4294967295#32

/-- The answer of CheckSequence for the transaction's version, the input's
sequence and the operand. -/
def sequenceAnswer (version sequence : BitVec 32) (v : Int) : Bool :=
  decide (2 ≤ version.toNat) && !sequence.msb &&
    (decide (sequence.toNat &&& 4259839 ≤ 4194303) == decide (v.toNat &&& 4259839 ≤ 4194303)) &&
    decide (v.toNat &&& 4259839 ≤ sequence.toNat &&& 4259839)

/-- Both numbers are heights or both are times. -/
private theorem same_kind (lock : Nat) (v : Int) :
    ((decide ((lock : Int) < 500000000) && decide (v < 500000000)) ||
      (decide ((500000000 : Int) ≤ lock) && decide (500000000 ≤ v))) =
      (decide (lock ≤ 499999999) == decide (v ≤ 499999999)) := by
  rw [show decide ((lock : Int) < 500000000) = decide (lock ≤ 499999999) from
      decide_eq_decide.mpr (by omega),
    show decide ((500000000 : Int) ≤ lock) = !decide (lock ≤ 499999999) by
      rw [← decide_not]; exact decide_eq_decide.mpr (by omega),
    show decide (v < 500000000) = decide (v ≤ 499999999) from decide_eq_decide.mpr (by omega),
    show decide ((500000000 : Int) ≤ v) = !decide (v ≤ 499999999) by
      rw [← decide_not]; exact decide_eq_decide.mpr (by omega)]
  cases decide (lock ≤ 499999999) <;> cases decide (v ≤ 499999999) <;> rfl

/-- Both masked numbers have the type flag or neither has it. -/
private theorem same_flag (a d : Nat) :
    ((decide (a < 4194304) && decide (d < 4194304)) ||
      (decide (4194304 ≤ a) && decide (4194304 ≤ d))) =
      (decide (a ≤ 4194303) == decide (d ≤ 4194303)) := by
  rw [show decide (a < 4194304) = decide (a ≤ 4194303) from decide_eq_decide.mpr (by omega),
    show decide (4194304 ≤ a) = !decide (a ≤ 4194303) by
      rw [← decide_not]; exact decide_eq_decide.mpr (by omega),
    show decide (d < 4194304) = decide (d ≤ 4194303) from decide_eq_decide.mpr (by omega),
    show decide (4194304 ≤ d) = !decide (d ≤ 4194303) by
      rw [← decide_not]; exact decide_eq_decide.mpr (by omega)]
  cases decide (a ≤ 4194303) <;> cases decide (d ≤ 4194303) <;> rfl

variable {ctx : SpendContext} {input : TxIn} {v : Int}

/-- The lock-time check of the reference. -/
theorem checkLockTime_answer (found : ctx.input = some input) :
    ctx.checkLockTime v =
      lockTimeAnswer ctx.tx.body.lockTime.toBitVec input.sequence.toBitVec v := by
  unfold SpendContext.checkLockTime lockTimeAnswer
  rw [found]
  have final : (input.sequence != 0xffffffff) = (input.sequence.toBitVec != 4294967295#32) := by
    rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, ne_eq, ne_eq, ← UInt32.toBitVec_inj]
    rfl
  have low : ctx.tx.body.lockTime.toBitVec.toNat = ctx.tx.body.lockTime.toNat := rfl
  have limit : SpendContext.lockTimeThreshold = 500000000 := rfl
  simp only [final, low, limit]
  rw [same_kind]

/-- The sequence check of the reference. -/
theorem checkSequence_answer (found : ctx.input = some input) :
    ctx.checkSequence v =
      sequenceAnswer ctx.tx.body.version.toBitVec input.sequence.toBitVec v := by
  unfold SpendContext.checkSequence sequenceAnswer
  rw [found]
  have sign : input.sequence.toNat.testBit 31 = input.sequence.toBitVec.msb := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD]
    rfl
  have version : decide (2 ≤ ctx.tx.body.version) =
      decide (2 ≤ ctx.tx.body.version.toBitVec.toNat) := by
    rw [decide_eq_decide, UInt32.le_iff_toNat_le]
    rfl
  have low : input.sequence.toBitVec.toNat = input.sequence.toNat := rfl
  have mask : SpendContext.sequenceLockTimeMask = 4259839 := rfl
  have flag : SpendContext.sequenceLockTimeTypeFlag = 4194304 := rfl
  simp only [sign, version, low, mask, flag]
  rw [same_flag]

end BtcLean.Impl.ISA.Spend
