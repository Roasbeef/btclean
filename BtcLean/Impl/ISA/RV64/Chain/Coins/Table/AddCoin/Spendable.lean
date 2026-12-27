import BtcLean.Chainstate.Unspendable
import BtcLean.Impl.ISA.RV64.Chain.Coins.TempCoin

/-!
# The test of a script that cannot be spent

`AddCoin` leaves out a coin whose script begins with `OP_RETURN` or is longer than 10000 bytes.
Both programs make this test on the size and on the first byte.

Checked claims:

* `spendable_iff`: the two tests of a spendable coin.
* `first_byte`: the test of the first byte in memory.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {c : Coin} {d : Word} {m : Memory}

/-- The script of a spendable coin. -/
theorem spendable_iff : c.isSpendable = true ↔ c.output.scriptPubKey.code.val.head? ≠ some 0x6a ∧
    c.output.scriptPubKey.code.val.length ≤ 10000 := by
  have iff := Script.isUnspendable_iff c.output.scriptPubKey
  unfold Coin.isSpendable
  cases eq : c.output.scriptPubKey.isUnspendable <;> rw [eq] at iff
  · simp only [Bool.false_eq_true, false_iff, not_or, Nat.not_lt] at iff
    simpa using iff
  · simp only [true_iff] at iff
    simp only [Bool.not_true, Bool.false_eq_true, false_iff, not_and, Nat.not_le]
    exact fun ne => iff.resolve_left ne

/-- The test of the first byte. -/
theorem first_byte {bytes : List UInt8} (same : Spells d bytes m) (some : 0 < bytes.length) :
    readLE m d 1 = 106#64 ↔ bytes.head? = .some 0x6a := by
  have byte := same 0 some
  rw [show d + Tokenizer.word 0 = d by simp [Tokenizer.word]] at byte
  cases bytes with
  | nil => simp at some
  | cons b bs =>
    rw [List.getElem_cons_zero] at byte
    rw [List.head?_cons, Option.some.injEq, ← UInt8.toBitVec_inj, ← byte]
    simp only [readLE, Nat.mul_zero, BitVec.shiftLeft_zero, BitVec.add_zero]
    generalize m d = x
    change _ ↔ x = 106#8
    clear byte same some
    constructor <;> intro eq <;> bv_decide

end BtcLean.Impl.ISA.RV64.Chain
