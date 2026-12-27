import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Numeral

/-!
  # The growth of the vector for the height in ContextualCheckBlock of Core on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The block of the vector is full, and the function asks for a new one with `size` bytes. The
next byte is `x`. -/
structure Growing (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word) (n size : Nat)
    (r v : Nat → Word) (m : Memory) (bytes : List UInt8) (x : UInt8) (rest b : Word) (cap : Nat)
    (u : Nat → Word) (heap : Memory) : Prop where
  /-- The guard and the library. -/
  host : Host p lib cell heap
  /-- The code. -/
  code : Linked p CoreBlockRV64.image heap
  /-- The vector. -/
  held : HeldVector p H (room r) (r 2 - 720#64) m bytes.length bytes b cap heap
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
  /-- The rest of the number. -/
  u22 : u 22 = rest
  /-- The end of the old block. -/
  u23 : u 23 = b + BitVec.ofNat 64 cap
  /-- The next byte. -/
  u24 : u 24 = x.toBitVec.setWidth 64
  /-- The size of the new block. -/
  u26 : u 26 = BitVec.ofNat 64 size
  /-- The number of bytes. -/
  u27 : u 27 = BitVec.ofNat 64 bytes.length
  /-- The other registers. -/
  kept : Keeps steady u v

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
