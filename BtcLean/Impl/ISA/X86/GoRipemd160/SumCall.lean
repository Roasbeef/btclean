import BtcLean.Impl.ISA.GoShortStream
import BtcLean.Impl.ISA.X86.GoRipemd160.Program

/-!
  # A call of the Sum method of btcd's RIPEMD-160 digest on x86-64

  Checked claims:
  * The record names the ranges and the permissions of a call.
-/

namespace BtcLean.Impl.ISA.X86.GoRipemd160

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- A call of Sum for the digest at RAX. The slice at RBX is empty and has room
for the hash. -/
structure SumCall (p : Permissions) (m : Memory) (r : Nat → Word) (msg : List UInt8) :
    Prop where
  /-- The return address. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The low half of the zero vector. -/
  zeroLow : r 46 = 0#64
  /-- The high half of the zero vector. -/
  zeroHigh : r 47 = 0#64
  /-- The frame and those of the called functions. -/
  stack : Owned (reads p) (writes p) 8 (r 4 - 520#64, 520)
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The slots of the arguments in the frame of the caller. -/
  args : Owned (reads p) (writes p) 8 (r 4 + 8#64, 32)
  /-- The bound of the stack can be read. -/
  guard : Shown (reads p) 8 (r 14 + 16#64, 8)
  /-- There is enough stack. -/
  room : Room m r 520
  /-- The digest. -/
  digest : Shown (reads p) 8 (r 0, 104)
  /-- The room for the hash. -/
  dst : Owned (reads p) (writes p) 1 (r 3, 20)
  /-- The slice is empty. -/
  size : r 1 = 0#64
  /-- The hash fits its capacity. -/
  cap : r 7 = 20#64
  /-- The digest covers the message. -/
  stream : GoShortDigest.Stream .ripemd160 m (r 0) msg
  /-- The total fits its counter. -/
  total : msg.length + 72 < 2 ^ 63
  /-- The ranges are apart. -/
  apart : List.Pairwise Apart [(r 4 - 520#64, 560), (r 14 + 16#64, 8), (r 0, 104), (r 3, 20)]

/-- The ranges that Sum may change. -/
abbrev sums (r : Nat → Word) : List (Word × Nat) :=
  [(r 4 - 520#64, 520), (r 4 + 8#64, 32), (r 3, 20)]

end BtcLean.Impl.ISA.X86.GoRipemd160
