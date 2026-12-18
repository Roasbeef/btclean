import BtcLean.Impl.ISA.X86.EvalStrictCounts

/-!
  # The pair of strict INTEGER conditions

  The checked comparisons write individual low bytes. The high
  bytes of both source registers are unrelated to the branch.

  Checked claims:
  * The combined condition is zero exactly for a nonempty INTEGER with tag two.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Strict

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Secp256k1
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data stop : Word} {sig : List UInt8} {a b n : Nat} {s t : State}

/-- Two SETcc writes and a low-byte OR combine the wrong-tag and
empty-length predicates. The result preserves the upper bits of the destination. -/
theorem tagBits (x y : Word) {tag count : Nat} (byte : tag < 256) (fit : count < 256) :
    (x &&& ~~~255 ||| if (!(word tag <<< 56 == (2 : BitVec 8).zeroExtend 64 <<< 56))
      then 1 else 0) |||
      (y &&& ~~~255 ||| if ((word count).truncate 32).zeroExtend 64 == 0
        then 1 else 0) &&& 255 =
      (x &&& ~~~255 ||| if tag = 2 ∧ count ≠ 0 then 0 else 1) := by
  have wrong : (!(word tag <<< 56 == (2 : BitVec 8).zeroExtend 64 <<< 56)) = true ↔
      tag ≠ 2 := by
    rw [show (2 : BitVec 8).zeroExtend 64 = word 2 by rfl,
      Bool.not_eq_true', Bool.eq_false_iff]
    exact not_congr (sameByte byte (by decide))
  have zero : (((word count).truncate 32).zeroExtend 64 == 0) = true ↔ count = 0 := by
    rw [beq_iff_eq, ← BitVec.toNat_inj]
    simp [word]
    omega
  simp only [wrong, zero]
  by_cases h : tag = 2 <;> by_cases k : count = 0 <;>
    simp only [h, k, ne_eq, not_true_eq_false, not_false_eq_true, and_false, true_and,
      false_and, ↓reduceIte] <;> bv_decide

/-- The zero flag reads just the low condition byte. -/
theorem tagTest (x : Word) (b : Word) (small : b = 0 ∨ b = 1) :
    (((((x &&& ~~~255 ||| b).truncate 8).signExtend 64).truncate 32).zeroExtend 64 == 0) =
      (b == 0) := by
  bv_decide

end BtcLean.Impl.ISA.X86.Eval.Strict
