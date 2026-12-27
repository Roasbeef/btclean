import BtcLean.Impl.ISA.GoShortStream
import BtcLean.Impl.ISA.X86.GoSha1.Program

/-!
  # A call of the Write method of btcd's SHA-1 digest on x86-64

  RAX points to the digest. RBX, RCX and RDI are the pointer, the length and
  the capacity of the slice with the new bytes. The method calls a function
  that is written in assembly. Afterwards it loads the address of the goroutine
  from the memory of the thread.

  Checked claims:
  * The record names the ranges and the permissions of a call.
-/

namespace BtcLean.Impl.ISA.X86.GoSha1

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- A call of Write. It adds `n` bytes to the digest. The slice has the capacity
`c`, and the digest covers the message `msg`. -/
structure WriteCall (p : Permissions) (m : Memory) (r : Nat → Word) (fs : Word) (n c : Nat)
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
  stack : Owned (reads p) (writes p) 8 (r 4 - 264#64, 264)
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The slots of the arguments in the frame of the caller. -/
  args : Owned (reads p) (writes p) 8 (r 4 + 8#64, 32)
  /-- The bound of the stack can be read. -/
  guard : Shown (reads p) 8 (r 14 + 16#64, 8)
  /-- There is enough stack. -/
  room : Room m r 264
  /-- The slot of the thread for the address of the goroutine can be read. -/
  slot : Shown (reads p) 8 (fs + 18446744073709551608#64, 8)
  /-- It has the address of the goroutine. -/
  routine : readLE m (fs + 18446744073709551608#64) 8 = r 14
  /-- The digest. -/
  digest : Owned (reads p) (writes p) 8 (r 0, 104)
  /-- The new bytes can be read. -/
  src : Shown (reads p) 1 (r 3, n)
  /-- The number of new bytes. -/
  count : r 1 = BitVec.ofNat 64 n
  /-- The capacity of the slice. -/
  cap : r 7 = BitVec.ofNat 64 c
  /-- The slice fits its capacity. -/
  fits : n ≤ c
  /-- The capacity is a positive number for signed comparisons. -/
  small : c < 2 ^ 63
  /-- The digest covers the message. -/
  stream : GoShortDigest.Stream .sha1 m (r 0) msg
  /-- The total fits its counter. -/
  total : msg.length + n < 2 ^ 63
  /-- The ranges are apart. -/
  apart : List.Pairwise Apart [(r 4 - 264#64, 304), (r 14 + 16#64, 8), (r 0, 104)]
  /-- The slot of the thread is apart from the stack. -/
  thread : Apart (r 4 - 264#64, 304) (fs + 18446744073709551608#64, 8)
  /-- The bytes may overlap only the bound of the stack. -/
  spare : List.Pairwise Apart [(r 3, n), (r 4 - 264#64, 304), (r 0, 104)]

/-- The ranges that Write may change. -/
abbrev written (r : Nat → Word) : List (Word × Nat) :=
  [(r 0, 104), (r 4 - 264#64, 264), (r 4 + 8#64, 32)]

end BtcLean.Impl.ISA.X86.GoSha1
