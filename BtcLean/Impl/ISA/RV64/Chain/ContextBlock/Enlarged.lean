import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Growing

/-!
  # The new block of the vector for the height in ContextualCheckBlock of Core on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data)
open Wide

/-- The function has a new block at `d` with `size` bytes, and the next byte `x` is in it. The
memory before the request is `h0`, and the memory after the request is `h1`. -/
structure Enlarged (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (n size : Nat) (r v : Nat → Word) (m : Memory) (bytes : List UInt8) (x : UInt8)
    (rest b d : Word) (cap : Nat) (h0 h1 : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The guard and the library. -/
  host : Host p lib cell heap
  /-- The code. -/
  code : Linked p CoreBlockRV64.image heap
  /-- The vector before the request. -/
  held : HeldVector p H (room r) (r 2 - 720#64) m bytes.length bytes b cap h0
  /-- The request. -/
  grant : H.Grant [(r 2 - 4896#64, 4096)] h0 h1 size d
  /-- The new block is no storage in use. -/
  fresh : Unused H h0 (d, size)
  /-- The function may read and write the new block. -/
  own : Owned p.readable p.writable 1 (d, size)
  /-- The function has written to the new block. -/
  stores : Changes [(d, size)] h1 heap
  /-- The next byte. -/
  byte : heap (d + word bytes.length) = x.toBitVec
  /-- Fixed memory is unchanged. -/
  later : Later p h0 heap
  /-- The largest size of a vector. -/
  limit : readLE heap (r 2 - 800#64) 8 = 9223372036854775807#64
  /-- The start of the old block. -/
  start : readLE heap (r 2 - 792#64) 8 = b
  /-- The script is still empty. -/
  script : readLE heap (r 2 - 476#64) 4 = 0#64
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 800#64
  /-- The number. -/
  u8 : u 8 = BitVec.ofNat 64 n
  /-- The new block. -/
  u10 : u 10 = d
  /-- The new block. -/
  u15 : u 15 = d
  /-- The rest of the number. -/
  u22 : u 22 = rest
  /-- The end of the old block. -/
  u23 : u 23 = b + BitVec.ofNat 64 cap
  /-- The end of the contents. -/
  u25 : u 25 = d + BitVec.ofNat 64 (bytes.length + 1)
  /-- The size of the new block. -/
  u26 : u 26 = BitVec.ofNat 64 size
  /-- The number of bytes. -/
  u27 : u 27 = BitVec.ofNat 64 bytes.length
  /-- The other registers. -/
  kept : Keeps steady u v

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
