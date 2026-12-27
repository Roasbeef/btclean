import BtcLean.Impl.ISA.RV64.CoreShortHash.Program

/-!
  # A call of Write of Core's SHA-1 or RIPEMD-160 on RV64

  A0 points to the hash object, A1 to the input, and A2 is its size.
-/

namespace BtcLean.Impl.ISA.RV64.CoreShortHash

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic

/-- What the caller of `Write` establishes. `r` are the registers at the call. -/
structure WriteCall (p : Permissions) (r : Nat → Word) (n : Nat) : Prop where
  /-- The return address is an instruction address. -/
  link : (r 1).toNat % 2 = 0
  /-- The function may use 1104 bytes below the stack pointer. -/
  stack : Owned p.readable p.writable 16 (r 2 - 1104#64, 1104)
  /-- The object can be used. -/
  ctx : Owned p.readable p.writable 8 (r 10, 96)
  /-- The input can be read. -/
  src : Shown p.readable 1 (r 11, n)
  /-- The size of the input. -/
  size : r 12 = BitVec.ofNat 64 n
  /-- The object is not on the stack of the function. -/
  one : Apart (r 2 - 1104#64, 1104) (r 10, 96)
  /-- Neither is the input. -/
  two : Apart (r 2 - 1104#64, 1104) (r 11, n)
  /-- The object and the input do not overlap. -/
  gap : Apart (r 10, 96) (r 11, n)

end BtcLean.Impl.ISA.RV64.CoreShortHash
