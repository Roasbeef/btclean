import BtcLean.Impl.ISA.RV64.Chain.ByteVector
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
  # The arguments of Core's script reader on x86-64

  The caller of `GetScriptOp` provides a cursor into a script, a place for the
  opcode and a vector for the data. All three lie in the caller's frame.

  Checked claims:
  * `ReadSite.nonnull`: the vector is not the null pointer that stands for no
    vector.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (ByteVector BytesAt)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {r : Nat → Word}
  {ptr b fs : Word} {c : Nat} {old bytes : List UInt8} {m : Memory}

/-- A call of the reader. The cursor at RDI leads to the bytes at `ptr`, RSI has
their end. The opcode goes to RDX and the data go to the vector at RCX, which has
its block at `b`. -/
structure ReadSite (p : Permissions) (H : Heap (UserData p)) (r : Nat → Word) (ptr b : Word)
    (c : Nat) (old bytes : List UInt8) (m : Memory) : Prop where
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 4200#64, 4200)
  /-- The return address. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The stack and the return address are in use. -/
  stackTaken : H.Owned m (r 4 - 4200#64) 4208
  /-- The cursor. -/
  cursor : Owned (reads p) (writes p) 8 (r 7, 8)
  /-- It is in use. -/
  cursorTaken : H.Owned m (r 7) 8
  /-- The place for the opcode. -/
  opcode : Owned (reads p) (writes p) 4 (r 2, 4)
  /-- It is in use. -/
  opcodeTaken : H.Owned m (r 2) 4
  /-- The vector object. -/
  object : Owned (reads p) (writes p) 8 (r 1, 24)
  /-- It is in use. -/
  objectTaken : H.Owned m (r 1) 24
  /-- The rest of the script. -/
  text : BytesAt (user p) ptr bytes m
  /-- It is not too long. -/
  small : bytes.length ≤ largeLimit
  /-- The vector. -/
  vector : ByteVector (user p) H (r 1) old b c m
  /-- The stack is apart from the cursor. -/
  offCursor : Apart (r 4 - 4200#64, 4208) (r 7, 8)
  /-- It is apart from the opcode. -/
  offOpcode : Apart (r 4 - 4200#64, 4208) (r 2, 4)
  /-- It is apart from the vector. -/
  offObject : Apart (r 4 - 4200#64, 4208) (r 1, 24)
  /-- It is apart from the block. -/
  offBlock : Apart (r 4 - 4200#64, 4208) (b, c)
  /-- The three places of the caller are apart from each other. -/
  one : Apart (r 7, 8) (r 2, 4)
  /-- See above. -/
  two : Apart (r 7, 8) (r 1, 24)
  /-- See above. -/
  three : Apart (r 2, 4) (r 1, 24)
  /-- The block is apart from them. -/
  blockCursor : Apart (b, c) (r 7, 8)
  /-- See above. -/
  blockOpcode : Apart (b, c) (r 2, 4)
  /-- See above. -/
  blockObject : Apart (b, c) (r 1, 24)
  /-- The cursor. -/
  at_ : readLE m (r 7) 8 = ptr
  /-- The end of the script. -/
  stop : r 6 = ptr + BitVec.ofNat 64 bytes.length

/-- The ranges that the reader may change. -/
def readRanges (r : Nat → Word) (b : Word) (c : Nat) : List (Word × Nat) :=
  [(r 7, 8), (r 2, 4), (r 1, 24), (b, c), (r 4 - 4200#64, 4200)]

/-- There is a vector. -/
theorem ReadSite.nonnull (h : ReadSite p H r ptr b c old bytes m) (host : Host p lib fs) :
    r 1 ≠ 0#64 := by
  have object := h.object
  exact host.live (by region)

end BtcLean.Impl.ISA.X86.Chain
