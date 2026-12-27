import BtcLean.Impl.ISA.RV64.WideGo

/-!
  # A call of btcd's SHA-1 block function on RV64

  Checked claims:
  * The record names the ranges and the permissions of a call.
-/

namespace BtcLean.Impl.ISA.RV64.GoSha1

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- A call of the block function with `n` blocks at `s`. The slice has the capacity `c`. -/
structure BlockCall (p : Permissions) (m : Memory) (r : Nat → Word) (n c : Nat) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The frame. -/
  stack : Owned p.readable p.writable 8 (r 2 - 72#64, 72)
  /-- The slots of the arguments in the frame of the caller. -/
  args : Owned p.readable p.writable 8 (r 2 + 8#64, 32)
  /-- The bound of the stack can be read. -/
  guard : Shown p.readable 8 (r 27 + 16#64, 8)
  /-- There is enough stack. -/
  room : Room m r 72
  /-- The number of bytes. -/
  count : r 12 = BitVec.ofNat 64 (64 * n)
  /-- The capacity. -/
  cap : r 13 = BitVec.ofNat 64 c
  /-- The blocks fit the capacity. -/
  fits : 64 * n ≤ c
  /-- The capacity is a positive number for signed comparisons. -/
  small : c < 2 ^ 63
  /-- The chaining words. -/
  state : Owned p.readable p.writable 4 (r 10, 20)
  /-- The blocks can be read. -/
  chunk : Shown p.readable 1 (r 11, 64 * n)
  /-- The ranges are apart. -/
  apart : List.Pairwise Apart [(r 2 - 72#64, 72), (r 2 + 8#64, 32), (r 27 + 16#64, 8), (r 10, 20)]
  /-- The bytes may overlap only the bound of the stack. -/
  spare : List.Pairwise Apart [(r 11, 64 * n), (r 2 - 72#64, 72), (r 2 + 8#64, 32), (r 10, 20)]

end BtcLean.Impl.ISA.RV64.GoSha1
