import BtcLean.Impl.ISA.GoShortStream
import BtcLean.Impl.ISA.X86.GoSha1.Program

/-!
  # A call of checkSum of btcd's SHA-1 digest on x86-64

  Checked claims:
  * The record names the ranges and the permissions of a call.
-/

namespace BtcLean.Impl.ISA.X86.GoSha1

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- A call of checkSum for the digest at RAX. -/
structure DigestCall (p : Permissions) (m : Memory) (r : Nat → Word) (fs : Word)
    (msg : List UInt8) : Prop where
  /-- The return address. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The low half of the zero vector. -/
  zeroLow : r 46 = 0#64
  /-- The high half of the zero vector. -/
  zeroHigh : r 47 = 0#64
  /-- The frame and those of the called functions. -/
  stack : Owned (reads p) (writes p) 8 (r 4 - 408#64, 408)
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The slots of the result and the argument in the frame of the caller. -/
  args : Owned (reads p) (writes p) 8 (r 4 + 8#64, 32)
  /-- The bound of the stack can be read. -/
  guard : Shown (reads p) 8 (r 14 + 16#64, 8)
  /-- There is enough stack. -/
  room : Room m r 408
  /-- The slot of the thread for the address of the goroutine can be read. -/
  slot : Shown (reads p) 8 (fs + 18446744073709551608#64, 8)
  /-- It has the address of the goroutine. -/
  routine : readLE m (fs + 18446744073709551608#64) 8 = r 14
  /-- The digest. -/
  digest : Owned (reads p) (writes p) 8 (r 0, 104)
  /-- The digest covers the message. -/
  stream : GoShortDigest.Stream .sha1 m (r 0) msg
  /-- The total fits its counter. -/
  total : msg.length + 72 < 2 ^ 63
  /-- The ranges are apart. -/
  apart : List.Pairwise Apart [(r 4 - 408#64, 448), (r 14 + 16#64, 8), (r 0, 104)]
  /-- The slot of the thread is apart from the stack. -/
  thread : Apart (r 4 - 408#64, 448) (fs + 18446744073709551608#64, 8)

end BtcLean.Impl.ISA.X86.GoSha1
