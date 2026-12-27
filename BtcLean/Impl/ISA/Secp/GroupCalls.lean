import BtcLean.Impl.ISA.Secp.Group

/-!
  # What the group functions can call

  Checked claims: none. This file defines the facts about the functions that a
  group function of libsecp256k1 calls.
-/

namespace BtcLean.Impl.ISA.Secp

open BtcLean.Impl.ISA.Tape

/-- The field functions and the doubling of a point. The number of the doubling is 25. -/
structure GroupCalls (F : Calls) : Prop extends FieldCalls F where
  /-- Function 25 doubles a point. -/
  double : Doubles (F 25)
  /-- It keeps the bounds of a point also for words that describe no point. -/
  doubleBounds : (⟨25, gejBounds, gejBounds⟩ : Promise).Kept F
  /-- The third coordinate of the double is the product of `y` and `z`. -/
  doubleZ : ∀ a, BtcLean.Impl.ISA.Tape.Within a gejBounds →
    coordinate (row (F 25) 16 a) 10 = coordinate a 5 * coordinate a 10

end BtcLean.Impl.ISA.Secp
