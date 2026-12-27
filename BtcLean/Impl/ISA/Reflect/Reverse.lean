import BtcLean.Impl.ISA.Reflect.Expr
import Std.Tactic.BVDecide

/-!
  # Words with reversed bytes

  A little-endian machine reads a big-endian word with its bytes in reverse
  order.

  Checked claims:

  * the bitwise function for the reversed word has the reversed value
-/

namespace BtcLean.Impl.ISA.Reflect

/-- The word with its bytes in reverse order. -/
def reverse (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 24 &&& 0x00ff00ff ||| x.rotateRight 8 &&& 0xff00ff00

/-- Reverse the bytes of a 64-bit word. -/
def reverse8 (x : BitVec 64) : BitVec 64 :=
  (reverse (x.setWidth 32)).setWidth 64 <<< 32 ||| (reverse ((x >>> 32).setWidth 32)).setWidth 64

/-- The bitwise function that reverses the bytes afterwards. -/
def Bits.reversed (b : Bits) : Bits :=
  Bits.apply Nat.lor ((b.rotate 24).map (Nat.land 0x00ff00ff))
    ((b.rotate 8).map (Nat.land 0xff00ff00))

/-- The value has its bytes in reverse order. -/
theorem Bits.den_reversed (b : Bits) (ρ : Nat → BitVec 32) :
    b.reversed.den ρ = reverse (b.den ρ) := by
  rw [reversed, den_apply .or, den_map .and, den_map .and, den_rotate (by decide),
    den_rotate (by decide), reverse]
  generalize b.den ρ = y
  bv_decide

end BtcLean.Impl.ISA.Reflect
