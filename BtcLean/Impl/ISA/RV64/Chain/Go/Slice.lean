import BtcLean.Impl.ISA.RV64.Chain.Go.Given

/-!
  # Slice headers among the inputs of a Go function

  A slice is a pointer, a length and a capacity of eight bytes each. The
  length is a Go int, so it is smaller than 2^63. So is the capacity, and it is
  not smaller than the length.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- The slice header at `a` has the length `n`. -/
structure Slice (S : Given) (a : Word) (n : Nat) : Prop where
  /-- The length field. -/
  len : readLE S.start (a + 8#64) 8 = BitVec.ofNat 64 n
  /-- It is a positive number of 64 bits or zero. -/
  small : n < 2 ^ 63
  /-- The capacity is at least the length. -/
  room : ∃ c, readLE S.start (a + 16#64) 8 = BitVec.ofNat 64 c ∧ n ≤ c ∧ c < 2 ^ 63

/-- The pointer of the slice header at `a`. -/
abbrev Given.data (S : Given) (a : Word) : Word := readLE S.start a 8

end BtcLean.Impl.ISA.RV64.Go
