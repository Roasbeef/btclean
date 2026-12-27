import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Frame
import BtcLean.Impl.ISA.RV64.Chain.HeldVector

/-!
  # The bytes of the height in the frame of ContextualCheckBlock in Core on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The registers that the function keeps while it builds the script for the height. -/
abbrev steady : List Nat := [3, 4, 9, 18, 19, 20, 21]

/-- The part of the stack below the saved registers. -/
abbrev room (r : Nat → Word) : Word × Nat := (r 2 - 17488#64, 17368)

/-- The function has written the bytes `bytes` of the number `n` to a vector on its stack. The
vector has a block at `b` for `cap` bytes. The memory was `m` and the registers were `v` when the
function started with the number. -/
structure Numeral (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word) (n : Nat)
    (r v : Nat → Word) (m : Memory) (bytes : List UInt8) (b : Word) (cap : Nat) (u : Nat → Word)
    (heap : Memory) : Prop where
  /-- The guard and the library. -/
  host : Host p lib cell heap
  /-- The code. -/
  code : Linked p CoreBlockRV64.image heap
  /-- The vector. -/
  held : HeldVector p H (room r) (r 2 - 720#64) m bytes.length bytes b cap heap
  /-- The block is small. -/
  few : cap ≤ 8
  /-- The largest size of a vector. -/
  limit : readLE heap (r 2 - 800#64) 8 = 9223372036854775807#64
  /-- The script is still empty. -/
  script : readLE heap (r 2 - 476#64) 4 = 0#64
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 800#64
  /-- The number. -/
  u8 : u 8 = BitVec.ofNat 64 n
  /-- The end of the bytes. -/
  u25 : u 25 = b + BitVec.ofNat 64 bytes.length
  /-- The other registers. -/
  kept : Keeps steady u v

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
