import BtcLean.Impl.ISA.HeapUnits

/-!
  # The storage that a growing script stack asks for

  A push onto a full `std::vector` asks for a block of twice the size. The
  size of such a request has no small bound, because a witness may put
  millions of elements on the first stack. So it uses up several units of the
  room. After every opcode the stack has at most 1,000 elements, and then a
  request is one unit.

  Checked claims:
  * `growth_free`: a push with free room in the block costs one unit.
  * `growth_share`: any push onto a stack of `n` elements costs at most
    `1 + share n` units, and the same holds for the next two pushes.
  * `wide_zero`: this is one unit for up to 1,192 elements.
-/

namespace BtcLean.Impl.ISA.Core

/-- The capacity after a reallocation: twice the size, and at least one. -/
def grown (n : Nat) : Nat := max 1 (2 * n)

/-- The units of room for a push onto a stack of `n` elements in a block for
`cap` elements. The new header needs a larger block only if the old one is
full. A push needs one more unit for the bytes of the new element. -/
def growth (n cap : Nat) : Nat := if n < cap then 1 else units (24 * grown n)

/-- The units of room that one push of an opcode may need in addition to the
one for the request, if the stack has `n` elements before the opcode. -/
def share (n : Nat) : Nat := (48 * (n + 2) + 8191) / 65536

/-- The units of room that an opcode may need in addition to one for each
request, if the stack has `n` elements before it. An opcode pushes at most
three elements. -/
def wide (n : Nat) : Nat := 3 * share n

/-- A stack inside its block does not grow. -/
theorem growth_free {n cap : Nat} (free : n < cap) : growth n cap = 1 := ite_eq_left free

/-- A full block is replaced by one of twice the size. -/
theorem growth_full {n cap : Nat} (full : cap ≤ n) : growth n cap = units (24 * grown n) :=
  ite_eq_right (by omega)

/-- A push needs at least one unit. -/
theorem growth_pos (n cap : Nat) : 1 ≤ growth n cap := by
  unfold growth units
  split <;> omega

/-- A push needs at most this much, also after two other pushes. -/
theorem growth_share {m n : Nat} (cap : Nat) (le : m ≤ n + 2) : growth m cap ≤ 1 + share n := by
  unfold growth units grown share
  split <;> omega

/-- One push. -/
theorem growth_wide (n cap : Nat) : growth n cap ≤ 1 + wide n := by
  have := growth_share (n := n) cap (by omega : n ≤ n + 2)
  unfold wide
  omega

/-- An opcode on a small stack needs one unit for each request. -/
theorem wide_zero {n : Nat} (few : n ≤ 1192) : wide n = 0 := by
  unfold wide share
  omega

/-- A larger stack may need more. -/
theorem share_mono {m n : Nat} (le : m ≤ n) : share m ≤ share n := by
  unfold share
  omega

/-- So may an opcode on it. -/
theorem wide_mono {m n : Nat} (le : m ≤ n) : wide m ≤ wide n :=
  Nat.mul_le_mul_left 3 (share_mono le)

end BtcLean.Impl.ISA.Core
