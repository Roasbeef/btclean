import Mathlib.Init

/-!
  # The layout of a hash opcode of btcd on RV64

  The functions for the five hash opcodes differ in the size of the frame, in
  the size of the digest and in the offsets of their parts.
-/

namespace BtcLean.Impl.ISA.RV64

/-- The numbers that tell one hash opcode from another. The offsets count from
the entry of the function. -/
structure DigestLayout where
  /-- The size of the frame. Its last four words hold the removed item and the
  address of the new array. -/
  size : Nat
  /-- The size of the digest. -/
  wide : Nat
  /-- The return point of the removal of the top item. -/
  popped : Nat
  /-- The return point of the allocation. -/
  made : Nat
  /-- The return point of the hash function. -/
  hashed : Nat
  /-- The start of the push, after the copies of the digest. -/
  copied : Nat
  /-- The end of the push. -/
  pushed : Nat

end BtcLean.Impl.ISA.RV64
