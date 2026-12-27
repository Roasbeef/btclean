import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Numeral
import BtcLean.Impl.ISA.RV64.Chain.HeldBlock

/-!
  # The finished bytes of the height in ContextualCheckBlock of Core on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The block at `b` with room for `cap` bytes starts with `bytes`. Registers have the pointers. -/
structure Spelled (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (r v : Nat → Word) (m : Memory) (spent : Nat) (bytes : List UInt8) (b : Word) (cap : Nat)
    (u : Nat → Word) (heap : Memory) : Prop where
  /-- The guard and the library. -/
  host : Host p lib cell heap
  /-- The code. -/
  code : Linked p CoreBlockRV64.image heap
  /-- The block. -/
  held : HeldBlock p H (room r) m spent bytes b cap heap
  /-- The end of the block. -/
  edge : readLE heap (r 2 - 792#64) 8 = b + BitVec.ofNat 64 cap
  /-- The script is still empty. -/
  script : readLE heap (r 2 - 476#64) 4 = 0#64
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 800#64
  /-- Nothing is left of the number. -/
  u22 : u 22 = 0#64
  /-- The end of the contents. -/
  u25 : u 25 = b + BitVec.ofNat 64 bytes.length
  /-- The start of the block. -/
  u26 : u 26 = b
  /-- The other registers. -/
  kept : Keeps steady u v

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
