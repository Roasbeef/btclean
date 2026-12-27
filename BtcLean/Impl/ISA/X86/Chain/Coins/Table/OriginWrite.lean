import BtcLean.Impl.ISA.Symbolic.Copies

/-!
# The code word that the x86-64 compiler writes in two steps

A coin has a code word with the height and the coinbase bit. The compiler copies the word in two
steps: first the bit, into a byte, then the other bits, into the word of that byte.

Checked claims:

* `origin_merged`: after the two steps the word is the word of the source.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic

/-- The function writes the height and the coinbase bit in two steps: the bit into a byte, then
the other bits into the word of that byte. The word is the one of the entry. -/
theorem origin_merged (m heap : Memory) (a x : Word) (old : BitVec 32) (byte : Word)
    (same : byte = (((old &&& 4294967294#32 ||| (readLE heap x 1).setWidth 32 &&& 1#32).setWidth
      64).setWidth 8).setWidth 64) :
    (((readLE (storeLE 1 m a byte) a 4).setWidth 32 &&& 1#32 |||
      (readLE heap x 4).setWidth 32 &&& 4294967294#32).setWidth 64) = readLE heap x 4 := by
  have stored : (readLE (storeLE 1 m a byte) a 4).getLsbD 0 = byte.getLsbD 0 := by
    rw [readLE_bit _ _ (show 4 ≤ 8 by omega)]
    simp [storeLE, show (0 / 8 : Nat) = 0 from rfl]
  have first : byte.getLsbD 0 = (readLE heap x 4).getLsbD 0 := by
    rw [same, readLE_bit _ _ (show 4 ≤ 8 by omega)]
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and,
      readLE_bit _ _ (show 1 ≤ 8 by omega)]
    simp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases zero : i = 0
  · subst zero
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and, stored, first]
    simp
  by_cases low : i < 32
  · simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and]
    revert zero
    interval_cases i <;> simp
  · simp [BitVec.getLsbD_setWidth, readLE_bit, low]

end BtcLean.Impl.ISA.X86.Chain
