import BtcLean.Impl.ISA.RV64.GoSha256.Program

/-!
  # A call of btcd's sha256.Sum256 on RV64

  Checked claims:
  * The record names the ranges and the permissions of a call.
-/

namespace BtcLean.Impl.ISA.RV64.GoSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- A call of Sum256 for the `n` bytes at A0. The slice has the capacity `c`. -/
structure SingleCall (p : Permissions) (m : Memory) (r : Nat → Word) (n c : Nat) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The frame and those of the called functions. -/
  stack : Owned p.readable p.writable 8 (r 2 - 720#64, 720)
  /-- The slots of the result and the arguments in the frame of the caller. -/
  args : Owned p.readable p.writable 8 (r 2 + 8#64, 56)
  /-- The bound of the stack can be read. -/
  guard : Shown p.readable 8 (r 27 + 16#64, 8)
  /-- The indicator of the goroutine. -/
  flag : Owned p.readable p.writable 1 (r 27 + 216#64, 1)
  /-- There is enough stack. -/
  room : Room m r 720
  /-- The bytes can be read. -/
  src : Shown p.readable 1 (r 10, n)
  /-- The number of bytes. -/
  count : r 11 = BitVec.ofNat 64 n
  /-- The capacity of the slice. -/
  cap : r 12 = BitVec.ofNat 64 c
  /-- The slice fits its capacity. -/
  fits : n ≤ c
  /-- The capacity is a positive number for signed comparisons. -/
  small : c < 2 ^ 63
  /-- The total fits its counter. -/
  total : n + 72 < 2 ^ 63
  /-- The ranges are apart. -/
  apart : List.Pairwise Apart [(r 2 - 720#64, 720), (r 2 + 8#64, 56), (r 27 + 16#64, 8),
    (r 27 + 216#64, 1)]
  /-- The bytes may overlap only the bound of the stack. -/
  spare : List.Pairwise Apart [(r 10, n), (r 2 - 720#64, 720), (r 2 + 8#64, 56), (r 27 + 216#64, 1)]

end BtcLean.Impl.ISA.RV64.GoSha256
