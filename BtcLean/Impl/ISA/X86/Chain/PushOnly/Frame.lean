import BtcLean.Impl.ISA.BlockImages.CoreBlockAMD64
import BtcLean.Impl.ISA.BlockImages.CoreConnectAMD64
import BtcLean.Impl.ISA.X86.Chain.Host

/-!
# The frame of Core's push-only test on x86-64

The function keeps the address of the script in RBP and the address of its
local opcode in RBX.
-/

namespace BtcLean.Impl.ISA.X86.Chain.PushOnly

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The registers and the frame during the loop. The function was called with
the registers `r` and the memory `m`. -/
structure Frame (p : Permissions) (fs : Word) (r : Nat → Word) (m : Memory) (u : Nat → Word)
    (heap : Memory) : Prop where
  /-- The code of the function. -/
  code : Linked p CoreConnectAMD64.image heap
  /-- The code of the script reader. -/
  callees : Linked p CoreBlockAMD64.image heap
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 56#64
  /-- The registers that the function does not use. -/
  kept : Keeps [12, 13, 14, 15] u r
  /-- The direction flag. -/
  df : Forward u
  /-- The caller's register 5. -/
  s5 : readLE heap (r 4 - 8#64) 8 = r 5
  /-- The caller's register 3. -/
  s3 : readLE heap (r 4 - 16#64) 8 = r 3
  /-- The copy of the guard. -/
  sg : readLE heap (r 4 - 32#64) 8 = readLE heap (fs + 40#64) 8
  /-- The return address. -/
  back : readLE heap (r 4) 8 = readLE m (r 4) 8
  /-- The function changed its stack. -/
  changes : Changes [(r 4 - 152#64, 152)] m heap

end BtcLean.Impl.ISA.X86.Chain.PushOnly
