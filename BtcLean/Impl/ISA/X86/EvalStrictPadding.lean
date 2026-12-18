import BtcLean.Impl.ISA.X86.EvalStrictTag
import BtcLean.Impl.ISA.X86.EvalStrictSecond

/-!
  # The strict DER signs and leading zeroes

  All sign checks read a single byte from the signature. A zero
  prefix is redundant when the next byte already has its sign clear.

  Checked claims:
  * The four-byte count comparisons and the sign tests use the measured values.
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

/-- An unsigned count below 256 fits a 32-bit move exactly. -/
theorem widen (x : Nat) (lt : x < 256) :
    ((word x).truncate 32).zeroExtend 64 = word x := by
  apply BitVec.eq_of_toNat_eq
  simp [word]
  omega

/-- The byte TEST yields the expected sign and zero tests. -/
theorem testByte (sig : List UInt8) (i : Nat) :
    let x := octet sig i
    let y := (((word x).truncate 8).signExtend 64).truncate 32
    decide (y.toInt < 0) = decide (128 ≤ x) ∧
      (y.zeroExtend 64 == 0) = decide (x = 0) := by
  unfold octet
  generalize sig.getD i 0 = v
  cases v
  decide +revert +kernel

/-- Comparing the aligned byte with zero tests the same sign and zero. -/
theorem compareByte (sig : List UInt8) (i : Nat) :
    let x := octet sig i
    let y := word x <<< 56
    let z := (0 : BitVec 8).zeroExtend 64 <<< 56
    decide ((y - z).toInt < 0) = decide (128 ≤ x) ∧ (y == z) = decide (x = 0) := by
  unfold octet
  generalize sig.getD i 0 = v
  cases v
  decide +revert +kernel

/-- Loading the byte then shifting DL by seven leaves just its sign bit in RDX. -/
theorem leadingBit (sig : List UInt8) (i : Nat) :
    let x := octet sig i
    let y := word x
    (y &&& -256) ||| ((y.truncate 8 >>> 7).zeroExtend 64) =
      if 128 ≤ x then 1 else 0 := by
  unfold octet
  generalize sig.getD i 0 = v
  cases v
  decide +revert +kernel

end BtcLean.Impl.ISA.X86.Eval.Strict
