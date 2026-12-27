import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Spelled

/-!
  # The script with the length of the height in ContextualCheckBlock of Core on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The expected script has one byte, which is the number of bytes of the height. -/
structure Headed (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (r v : Nat → Word) (m : Memory) (spent : Nat) (bytes : List UInt8) (b : Word) (cap : Nat)
    (u : Nat → Word) (heap : Memory) : Prop where
  /-- The guard and the library. -/
  host : Host p lib cell heap
  /-- The code. -/
  code : Linked p CoreBlockRV64.image heap
  /-- The block with the bytes of the height. -/
  held : HeldBlock p H (room r) m spent bytes b cap heap
  /-- The end of the block. -/
  edge : readLE heap (r 2 - 792#64) 8 = b + BitVec.ofNat 64 cap
  /-- The size of the script. -/
  script : readLE heap (r 2 - 476#64) 4 = 1#64
  /-- The first byte of the script. -/
  first : readLE heap (r 2 - 504#64) 1 = BitVec.ofNat 64 bytes.length
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 800#64
  /-- The number of bytes. -/
  u16 : u 16 = BitVec.ofNat 64 bytes.length
  /-- Nothing is left of the number. -/
  u22 : u 22 = 0#64
  /-- The number of bytes. -/
  u23 : u 23 = BitVec.ofNat 64 bytes.length
  /-- The script. -/
  u24 : u 24 = r 2 - 504#64
  /-- The end of the bytes. -/
  u25 : u 25 = b + BitVec.ofNat 64 bytes.length
  /-- The start of the bytes. -/
  u26 : u 26 = b
  /-- The size of the script. -/
  u27 : u 27 = 1#64
  /-- The other registers. -/
  kept : Keeps steady u v

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
