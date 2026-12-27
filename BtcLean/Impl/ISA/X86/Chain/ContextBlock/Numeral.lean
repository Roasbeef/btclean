import BtcLean.Impl.ISA.RV64.Chain.VectorPush
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Desk

/-!
  # The type `Numeral`

  This type belongs to `PushByte.lean`:
  one more byte of the height in ContextualCheckBlock of Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (HeldVector)
open Wide

/-- The part of the stack below the copy of the guard. -/
abbrev room (r : Nat → Word) : Word × Nat := (r 4 - 17544#64, 17480)

/-- The function has written the bytes `bytes` of the number `n` to a vector on its stack. The
vector has a block at `b` for `cap` bytes. The memory was `m` when the function started with the
number. -/
structure Numeral (p : Permissions) (H : Heap (UserData p)) (n : Nat) (r : Nat → Word)
    (m : Memory) (bytes : List UInt8) (b : Word) (cap : Nat) (u : Nat → Word) (heap : Memory) :
    Prop where
  /-- The frame. -/
  desk : Desk p r u heap
  /-- The vector. -/
  held : HeldVector (user p) H (room r) (r 4 - 680#64) m bytes.length bytes b cap heap
  /-- The block is small. -/
  few : cap ≤ 8
  /-- The script is still empty. -/
  script : readLE heap (r 4 - 412#64) 4 = 0#64
  /-- The number. -/
  u3 : u 3 = .ofNat 64 n
  /-- The number again. -/
  u14 : u 14 = .ofNat 64 n

end BtcLean.Impl.ISA.X86.Chain.ContextBlock
