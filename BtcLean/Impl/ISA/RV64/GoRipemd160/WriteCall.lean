import BtcLean.Impl.ISA.GoShortStream
import BtcLean.Impl.ISA.RV64.GoRipemd160.Program

/-!
  # A call of the Write method of btcd's RIPEMD-160 digest on RV64

  Checked claims:
  * The record names the ranges and the permissions of a call.
-/

namespace BtcLean.Impl.ISA.RV64.GoRipemd160

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- A call of Write. It adds `n` bytes at A1 to the digest at A0. The slice has
the capacity `c`, and the digest covers the message `msg`. -/
structure WriteCall (p : Permissions) (m : Memory) (r : Nat → Word) (n c : Nat)
    (msg : List UInt8) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The frame and those of the called functions. -/
  stack : Owned p.readable p.writable 8 (r 2 - 144#64, 144)
  /-- The slots of the arguments in the frame of the caller. -/
  args : Owned p.readable p.writable 8 (r 2 + 8#64, 32)
  /-- The bound of the stack can be read. -/
  guard : Shown p.readable 8 (r 27 + 16#64, 8)
  /-- There is enough stack. -/
  room : Room m r 144
  /-- The digest. -/
  digest : Owned p.readable p.writable 8 (r 10, 104)
  /-- The new bytes can be read. -/
  src : Shown p.readable 1 (r 11, n)
  /-- The number of new bytes. -/
  count : r 12 = BitVec.ofNat 64 n
  /-- The capacity of the slice. -/
  cap : r 13 = BitVec.ofNat 64 c
  /-- The slice fits its capacity. -/
  fits : n ≤ c
  /-- The capacity is a positive number for signed comparisons. -/
  small : c < 2 ^ 63
  /-- The digest covers the message. -/
  stream : GoShortDigest.Stream .ripemd160 m (r 10) msg
  /-- The total fits its counter. -/
  total : msg.length + n < 2 ^ 63
  /-- The ranges are apart. -/
  apart : List.Pairwise Apart [(r 2 - 144#64, 144), (r 2 + 8#64, 32), (r 27 + 16#64, 8),
    (r 10, 104)]
  /-- The bytes may overlap only the bound of the stack. -/
  spare : List.Pairwise Apart [(r 11, n), (r 2 - 144#64, 144), (r 2 + 8#64, 32), (r 10, 104)]

/-- The ranges that Write may change. -/
abbrev writes (r : Nat → Word) : List (Word × Nat) :=
  [(r 10, 104), (r 2 - 144#64, 144), (r 2 + 8#64, 32)]

end BtcLean.Impl.ISA.RV64.GoRipemd160
