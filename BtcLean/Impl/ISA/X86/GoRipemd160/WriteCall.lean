import BtcLean.Impl.ISA.GoShortStream
import BtcLean.Impl.ISA.X86.GoRipemd160.Program

/-!
  # A call of the Write method of btcd's RIPEMD-160 digest on x86-64

  RAX points to the digest. RBX, RCX and RDI are the pointer, the length and
  the capacity of the slice with the new bytes.

  Checked claims:
  * The record names the ranges and the permissions of a call.
-/

namespace BtcLean.Impl.ISA.X86.GoRipemd160

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- A call of Write. It adds `n` bytes to the digest. The slice has the capacity
`c`, and the digest covers the message `msg`. -/
structure WriteCall (p : Permissions) (m : Memory) (r : Nat → Word) (n c : Nat)
    (msg : List UInt8) : Prop where
  /-- The return address. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The frame and those of the called functions. -/
  stack : Owned (reads p) (writes p) 8 (r 4 - 224#64, 224)
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The slots of the arguments in the frame of the caller. -/
  args : Owned (reads p) (writes p) 8 (r 4 + 8#64, 32)
  /-- The bound of the stack can be read. -/
  guard : Shown (reads p) 8 (r 14 + 16#64, 8)
  /-- There is enough stack. -/
  room : Room m r 224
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
  stream : GoShortDigest.Stream .ripemd160 m (r 0) msg
  /-- The total fits its counter. -/
  total : msg.length + n < 2 ^ 63
  /-- The ranges are apart. -/
  apart : List.Pairwise Apart [(r 4 - 224#64, 264), (r 14 + 16#64, 8), (r 0, 104)]
  /-- The bytes may overlap only the bound of the stack. -/
  spare : List.Pairwise Apart [(r 3, n), (r 4 - 224#64, 264), (r 0, 104)]

/-- The ranges that Write may change. -/
abbrev written (r : Nat → Word) : List (Word × Nat) :=
  [(r 0, 104), (r 4 - 224#64, 224), (r 4 + 8#64, 32)]

end BtcLean.Impl.ISA.X86.GoRipemd160
