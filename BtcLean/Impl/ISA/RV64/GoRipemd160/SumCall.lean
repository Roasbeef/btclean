import BtcLean.Impl.ISA.GoShortStream
import BtcLean.Impl.ISA.RV64.GoRipemd160.Program

/-!
  # A call of the Sum method of btcd's RIPEMD-160 digest on RV64

  The caller gives an empty slice with room for the hash.

  Checked claims:
  * The record names the ranges and the permissions of a call.
-/

namespace BtcLean.Impl.ISA.RV64.GoRipemd160

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- A call of Sum for the digest at A0 and the empty slice at A1. -/
structure SumCall (p : Permissions) (m : Memory) (r : Nat → Word) (msg : List UInt8) :
    Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The frame and those of the called functions. -/
  stack : Owned p.readable p.writable 8 (r 2 - 432#64, 432)
  /-- The slots of the arguments in the frame of the caller. -/
  args : Owned p.readable p.writable 8 (r 2 + 8#64, 32)
  /-- The bound of the stack can be read. -/
  guard : Shown p.readable 8 (r 27 + 16#64, 8)
  /-- There is enough stack. -/
  room : Room m r 432
  /-- The digest. -/
  digest : Shown p.readable 8 (r 10, 104)
  /-- The room for the hash. -/
  dst : Owned p.readable p.writable 1 (r 11, 20)
  /-- The slice is empty. -/
  size : r 12 = 0#64
  /-- The hash fits its capacity. -/
  cap : r 13 = 20#64
  /-- The digest covers the message. -/
  stream : GoShortDigest.Stream .ripemd160 m (r 10) msg
  /-- The total fits its counter. -/
  total : msg.length + 72 < 2 ^ 63
  /-- The ranges are apart. -/
  apart : List.Pairwise Apart [(r 2 - 432#64, 432), (r 2 + 8#64, 32), (r 27 + 16#64, 8),
    (r 10, 104), (r 11, 20)]

/-- The ranges that Sum may change. -/
abbrev sums (r : Nat → Word) : List (Word × Nat) :=
  [(r 2 - 432#64, 432), (r 2 + 8#64, 32), (r 11, 20)]

end BtcLean.Impl.ISA.RV64.GoRipemd160
