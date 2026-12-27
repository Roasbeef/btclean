import BtcLean.Impl.ISA.GoShortStream
import BtcLean.Impl.ISA.RV64.GoSha1.Program

/-!
  # A call of checkSum of btcd's SHA-1 digest on RV64

  Checked claims:
  * The record names the ranges and the permissions of a call.
-/

namespace BtcLean.Impl.ISA.RV64.GoSha1

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- A call of checkSum for the digest at A0. -/
structure DigestCall (p : Permissions) (m : Memory) (r : Nat → Word) (msg : List UInt8) :
    Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The frame and those of the called functions. -/
  stack : Owned p.readable p.writable 8 (r 2 - 296#64, 296)
  /-- The slots of the result and the argument in the frame of the caller. -/
  args : Owned p.readable p.writable 8 (r 2 + 8#64, 32)
  /-- The bound of the stack can be read. -/
  guard : Shown p.readable 8 (r 27 + 16#64, 8)
  /-- There is enough stack. -/
  room : Room m r 296
  /-- The digest. -/
  digest : Owned p.readable p.writable 8 (r 10, 104)
  /-- The digest covers the message. -/
  stream : GoShortDigest.Stream .sha1 m (r 10) msg
  /-- The total fits its counter. -/
  total : msg.length + 72 < 2 ^ 63
  /-- The ranges are apart. -/
  apart : List.Pairwise Apart [(r 2 - 296#64, 296), (r 2 + 8#64, 32), (r 27 + 16#64, 8),
    (r 10, 104)]

end BtcLean.Impl.ISA.RV64.GoSha1
