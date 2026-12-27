import BtcLean.Impl.ISA.X86.GoSha256.BlockData
import BtcLean.Impl.ISA.X86.Wide.Go

/-!
  # A call of btcd's SHA-256 block function on x86-64

  RAX points to the digest. RBX, RCX and RDI are the pointer, the length and
  the capacity of the slice with the blocks.

  Checked claims:
  * The record names the ranges and the permissions of a call.
-/

namespace BtcLean.Impl.ISA.X86.GoSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- A call of the block function with `n` blocks. The slice has the capacity `c`. -/
structure BlockCall (p : Permissions) (m : Memory) (r : Nat → Word) (n c : Nat) : Prop where
  /-- The return address. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The frame. -/
  stack : Owned (reads p) (writes p) 8 (r 4 - 344#64, 344)
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The slots of the arguments in the frame of the caller. -/
  args : Owned (reads p) (writes p) 8 (r 4 + 8#64, 32)
  /-- The stack bound of the goroutine can be read. -/
  guard : Shown (reads p) 8 (r 14 + 16#64, 8)
  /-- There is enough stack. -/
  room : Room m r 344
  /-- The number of bytes. -/
  count : r 1 = BitVec.ofNat 64 (64 * n)
  /-- The capacity. -/
  cap : r 7 = BitVec.ofNat 64 c
  /-- The blocks fit the capacity. -/
  fits : 64 * n ≤ c
  /-- The capacity is a positive number for signed comparisons. -/
  small : c < 2 ^ 63
  /-- The chaining words. -/
  state : Owned (reads p) (writes p) 1 (r 0, 32)
  /-- The blocks can be read. -/
  chunk : Shown (reads p) 1 (r 3, 64 * n)
  /-- The frame and the arguments are apart from the chaining words. -/
  one : Apart (r 4 - 344#64, 384) (r 0, 32)
  /-- They are apart from the blocks. -/
  two : Apart (r 4 - 344#64, 384) (r 3, 64 * n)
  /-- The chaining words are apart from the blocks. -/
  gap : Apart (r 0, 32) (r 3, 64 * n)

end BtcLean.Impl.ISA.X86.GoSha256
