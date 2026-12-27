import BtcLean.Impl.ISA.X86.GoSha256.Program

/-!
  # A call of btcd's sha256.Sum256 on x86-64

  Checked claims:
  * The record names the ranges and the permissions of a call.
-/

namespace BtcLean.Impl.ISA.X86.GoSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- A call of Sum256 for the `n` bytes at RAX. The slice has the capacity `c`. -/
structure SingleCall (p : Permissions) (m : Memory) (r : Nat → Word) (n c : Nat) : Prop where
  /-- The return address. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The low half of the zero vector. -/
  zeroLow : r 46 = 0#64
  /-- The high half of the zero vector. -/
  zeroHigh : r 47 = 0#64
  /-- The frame and those of the called functions. -/
  stack : Owned (reads p) (writes p) 8 (r 4 - 1064#64, 1064)
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The slots of the result and the arguments in the frame of the caller. -/
  args : Owned (reads p) (writes p) 8 (r 4 + 8#64, 56)
  /-- The bound of the stack can be read. -/
  guard : Shown (reads p) 8 (r 14 + 16#64, 8)
  /-- The indicator of the goroutine. -/
  flag : Owned (reads p) (writes p) 1 (r 14 + 216#64, 1)
  /-- There is enough stack. -/
  room : Room m r 1064
  /-- The bytes can be read. -/
  src : Shown (reads p) 1 (r 0, n)
  /-- The number of bytes. -/
  count : r 3 = BitVec.ofNat 64 n
  /-- The capacity of the slice. -/
  cap : r 1 = BitVec.ofNat 64 c
  /-- The slice fits its capacity. -/
  fits : n ≤ c
  /-- The capacity is a positive number for signed comparisons. -/
  small : c < 2 ^ 63
  /-- The total fits its counter. -/
  total : n + 72 < 2 ^ 63
  /-- The ranges are apart. -/
  apart : List.Pairwise Apart [(r 4 - 1064#64, 1128), (r 14 + 16#64, 8), (r 14 + 216#64, 1)]
  /-- The bytes may overlap only the bound of the stack. -/
  spare : List.Pairwise Apart [(r 0, n), (r 4 - 1064#64, 1128), (r 14 + 216#64, 1)]

end BtcLean.Impl.ISA.X86.GoSha256
