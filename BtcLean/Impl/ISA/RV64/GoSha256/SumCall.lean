import BtcLean.Impl.ISA.RV64.GoSha256.Program
import BtcLean.Impl.ISA.ShaStream

/-!
  # A call of the Sum method of btcd's SHA-256 digest on RV64

  Checked claims:
  * The record names the ranges and the permissions of a call.
-/

namespace BtcLean.Impl.ISA.RV64.GoSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- A call of Sum for the digest at A0. The other registers have the slice that
gets the hash at its end. -/
structure SumCall (p : Permissions) (m : Memory) (r : Nat → Word) (msg : List UInt8) :
    Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The frame and those of the called functions. -/
  stack : Owned p.readable p.writable 8 (r 2 - 528#64, 528)
  /-- The slots of the arguments in the frame of the caller. -/
  args : Owned p.readable p.writable 8 (r 2 + 8#64, 32)
  /-- The bound of the stack can be read. -/
  guard : Shown p.readable 8 (r 27 + 16#64, 8)
  /-- The indicator of the goroutine. -/
  flag : Owned p.readable p.writable 1 (r 27 + 216#64, 1)
  /-- There is enough stack. -/
  room : Room m r 528
  /-- The digest can be read. -/
  digest : Shown p.readable 8 (r 10, 120)
  /-- The digest covers the message. -/
  stream : ShaStream.At m (r 10) msg
  /-- The total fits its counter. -/
  total : msg.length + 72 < 2 ^ 63
  /-- The ranges are apart. -/
  apart : List.Pairwise Apart [(r 2 - 528#64, 528), (r 2 + 8#64, 32), (r 27 + 16#64, 8),
    (r 27 + 216#64, 1), (r 10, 120)]

end BtcLean.Impl.ISA.RV64.GoSha256
