import BtcLean.Impl.ISA.RV64.Chain.ByteVector

/-!
  # The arguments of Core's script reader

  The caller of `GetScriptOp` provides a cursor into a script, a place for the
  opcode and a vector for the data. All three lie in the caller's frame.

  Checked claims:
  * `ReadSite.nonnull`: the vector is not the null pointer that stands for no
    vector.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {r : Nat → Word}
  {ptr b cell : Word} {c : Nat} {old bytes : List UInt8} {m : Memory}

/-- A call of the reader. The cursor at A0 leads to the bytes at `ptr`, A1 has
their end. The opcode goes to A2 and the data go to the vector at A3, which has
its block at `b`. -/
structure ReadSite (p : Permissions) (H : Heap (Data p)) (r : Nat → Word) (ptr b : Word) (c : Nat)
    (old bytes : List UInt8) (m : Memory) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (r 2 - 4208#64, 4208)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 2 - 4208#64) 4208
  /-- The cursor. -/
  cursor : Owned p.readable p.writable 8 (r 10, 8)
  /-- It is in use. -/
  cursorTaken : H.Owned m (r 10) 8
  /-- The place for the opcode. -/
  opcode : Owned p.readable p.writable 4 (r 12, 4)
  /-- It is in use. -/
  opcodeTaken : H.Owned m (r 12) 4
  /-- The vector object. -/
  object : Owned p.readable p.writable 8 (r 13, 24)
  /-- It is in use. -/
  objectTaken : H.Owned m (r 13) 24
  /-- The rest of the script. -/
  text : BytesAt p ptr bytes m
  /-- It is not too long. -/
  small : bytes.length ≤ largeLimit
  /-- The vector. -/
  vector : ByteVector p H (r 13) old b c m
  /-- The stack is apart from the cursor. -/
  offCursor : Apart (r 2 - 4208#64, 4208) (r 10, 8)
  /-- It is apart from the opcode. -/
  offOpcode : Apart (r 2 - 4208#64, 4208) (r 12, 4)
  /-- It is apart from the vector. -/
  offObject : Apart (r 2 - 4208#64, 4208) (r 13, 24)
  /-- It is apart from the block. -/
  offBlock : Apart (r 2 - 4208#64, 4208) (b, c)
  /-- The three places of the caller are apart from each other. -/
  one : Apart (r 10, 8) (r 12, 4)
  /-- See above. -/
  two : Apart (r 10, 8) (r 13, 24)
  /-- See above. -/
  three : Apart (r 12, 4) (r 13, 24)
  /-- The block is apart from them. -/
  blockCursor : Apart (b, c) (r 10, 8)
  /-- See above. -/
  blockOpcode : Apart (b, c) (r 12, 4)
  /-- See above. -/
  blockObject : Apart (b, c) (r 13, 24)
  /-- The cursor. -/
  at_ : readLE m (r 10) 8 = ptr
  /-- The end of the script. -/
  stop : r 11 = ptr + BitVec.ofNat 64 bytes.length

/-- The ranges that the reader may change. -/
def readRanges (r : Nat → Word) (b : Word) (c : Nat) : List (Word × Nat) :=
  [(r 10, 8), (r 12, 4), (r 13, 24), (b, c), (r 2 - 4208#64, 4208)]

/-- There is a vector. -/
theorem ReadSite.nonnull (h : ReadSite p H r ptr b c old bytes m) (host : Host p lib cell m) :
    r 13 ≠ 0#64 := by
  have object := h.object
  exact host.live (by region)

end BtcLean.Impl.ISA.RV64.Chain
