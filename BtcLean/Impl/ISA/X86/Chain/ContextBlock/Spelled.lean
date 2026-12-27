import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Numeral

/-!
  # The type `Spelled`

  This type belongs to `SignTest.lean`:
  the sign of the height in ContextualCheckBlock of Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (HeldBlock)
open Wide

/-- The block at `b` with room for `cap` bytes starts with `bytes`, the finished bytes of the
height. Registers have the pointers. -/
structure Spelled (p : Permissions) (H : Heap (UserData p)) (r : Nat → Word) (m : Memory)
    (spent : Nat) (bytes : List UInt8) (b : Word) (cap : Nat) (u : Nat → Word) (heap : Memory) :
    Prop where
  /-- The frame. -/
  desk : Desk p r u heap
  /-- The block. -/
  held : HeldBlock (user p) H (room r) m spent bytes b cap heap
  /-- The script is still empty. -/
  script : readLE heap (r 4 - 412#64) 4 = 0#64
  /-- The size of the block is on the stack. -/
  size : readLE heap (r 4 - 760#64) 8 = .ofNat 64 cap
  /-- So is the number of bytes. -/
  count : readLE heap (r 4 - 768#64) 8 = .ofNat 64 bytes.length
  /-- The number of bytes. -/
  u0 : u 0 = .ofNat 64 bytes.length
  /-- The end of the bytes. -/
  u1 : u 1 = b + .ofNat 64 bytes.length
  /-- The size of the script. -/
  u2 : u 2 = 0#64
  /-- The start of the block. -/
  u3 : u 3 = b
  /-- The number of bytes. -/
  u8 : u 8 = .ofNat 64 bytes.length
  /-- Nothing is left of the number. -/
  u13 : u 13 = 0#64
  /-- The number of bytes. -/
  u15 : u 15 = .ofNat 64 bytes.length

end BtcLean.Impl.ISA.X86.Chain.ContextBlock
