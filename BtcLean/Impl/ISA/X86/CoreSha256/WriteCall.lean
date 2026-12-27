import BtcLean.Impl.ISA.X86.CoreSha256.Program

/-!
  # A call of Core's CSHA256::Write on x86-64

  RDI points to the hash object, RSI to the input, and RDX is its size.
-/

namespace BtcLean.Impl.ISA.X86.CoreSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- What the caller of `Write` establishes. `r` are the registers at the call. -/
structure WriteCall (p : Permissions) (m : Memory) (r : Nat → Word) (n : Nat) : Prop where
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The function may use 1096 bytes below the return address. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 1096#64, 1096)
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The object can be used. -/
  ctx : Owned (reads p) (writes p) 1 (r 7, 104)
  /-- The input can be read. -/
  src : Shown (reads p) 1 (r 6, n)
  /-- The size of the input. -/
  size : r 2 = BitVec.ofNat 64 n
  /-- The object is not on the stack of the function. -/
  one : Apart (r 4 - 1096#64, 1104) (r 7, 104)
  /-- Neither is the input. -/
  two : Apart (r 4 - 1096#64, 1104) (r 6, n)
  /-- The object and the input do not overlap. -/
  gap : Apart (r 7, 104) (r 6, n)

end BtcLean.Impl.ISA.X86.CoreSha256
