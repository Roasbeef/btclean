import BtcLean.Impl.ISA.X86.EvalPubKeyDerInput
import BtcLean.Impl.ISA.Core.SecpShortPair

/-!
  # Byte readback for the short DER field stores

  The variable copies can repeat an earlier destination byte. At
  each covered offset the last store supplies the source byte at
  the same position in the significant payload.

  Checked claims:
  * A store reads back every covered source byte and preserves every
    other position in a 32-byte slot.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open VectorFrame (zeroAdd addZero)
open BtcLean.Impl.ISA.Core.SecpParse
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {m heap : Memory} {src dst : Word} {a : List UInt8} {k n off width j : Nat}

private theorem lane (m : Memory) (a : Word)
    (kind : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8)
    (lt : j < width) :
    (readLE m a width >>> (8 * j)).truncate 8 = m (a + word j) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rcases kind with rfl | rfl | rfl | rfl <;>
    interval_cases j <;> interval_cases i <;> simp [readLE, word]

/-- A copy writes each byte of its measured source word to the same
offset in the destination range. -/
theorem lane_hit (heap : Memory) (dst : Word)
    (kind : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8)
    (source : FieldAt m src a) (fits : off + width ≤ a.length)
    (hit : off ≤ j ∧ j < off + width) :
    storeLE width heap (dst + word (32 - a.length + off)) (readLE m (src + word off) width)
      (dst + word (32 - a.length + j)) = (a[j]'(by omega)).toBitVec := by
  have range : j - off < width := by omega
  have diff : dst + word (32 - a.length + j) - (dst + word (32 - a.length + off)) =
      word (j - off) := by
    rw [← BitVec.sub_sub, BitVec.add_comm dst, BitVec.add_sub_cancel,
      Tokenizer.word_sub (by omega)]
    congr 1
    omega
  have small : (word (j - off)).toNat = j - off := Nat.mod_eq_of_lt (by omega)
  simp only [storeLE, diff, small, ite_eq_left range]
  rw [lane _ _ kind range, BitVec.add_assoc, word, word, ← BitVec.ofNat_add,
    Nat.add_sub_of_le hit.1]
  exact source j (by omega)

/-- A byte outside the current store retains its prior value, even when
the current write overlaps a previous one. -/
theorem lane_miss (heap : Memory) (dst v : Word)
    (fits : off + width ≤ 32) (small : j < 32)
    (miss : ¬(off ≤ j ∧ j < off + width)) :
    storeLE width heap (dst + word off) v (dst + word j) = heap (dst + word j) := by
  rw [storeLE, ← BitVec.sub_sub, BitVec.add_comm dst, BitVec.add_sub_cancel]
  apply ite_eq_right
  simp only [word, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

end BtcLean.Impl.ISA.X86.Eval.PubKey
