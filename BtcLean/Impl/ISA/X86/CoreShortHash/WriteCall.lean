import BtcLean.Impl.ISA.X86.CoreShortHash.Program

/-!
  # A call of Write of Core's SHA-1 or RIPEMD-160 on x86-64

  RDI points to the hash object, RSI to the input, and RDX is its size.
-/

namespace BtcLean.Impl.ISA.X86.CoreShortHash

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
  /-- The function may use 216 bytes below the return address. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 216#64, 216)
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The object can be used. -/
  ctx : Owned (reads p) (writes p) 1 (r 7, 96)
  /-- The input can be read. -/
  src : Shown (reads p) 1 (r 6, n)
  /-- The size of the input. -/
  size : r 2 = BitVec.ofNat 64 n
  /-- The object is not on the stack of the function. -/
  one : Apart (r 4 - 216#64, 224) (r 7, 96)
  /-- Neither is the input. -/
  two : Apart (r 4 - 216#64, 224) (r 6, n)
  /-- The object and the input do not overlap. -/
  gap : Apart (r 7, 96) (r 6, n)

end BtcLean.Impl.ISA.X86.CoreShortHash
