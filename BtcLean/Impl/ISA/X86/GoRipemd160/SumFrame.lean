import BtcLean.Impl.ISA.X86.GoRipemd160.SumCall

/-!
  # The frame of the Sum method of btcd's RIPEMD-160 digest on x86-64

  Checked claims:
  * The record names what holds in every part of the function.
-/

namespace BtcLean.Impl.ISA.X86.GoRipemd160

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The state after the entry of Sum. -/
structure SumFrame (p : Permissions) (m : Memory) (r : Nat → Word) (u : Nat → Word)
    (heap : Memory) : Prop where
  /-- The program is in memory. -/
  prog : Program p heap
  /-- The stack pointer. -/
  top : u 4 = r 4 - 288#64
  /-- The kept registers without the frame pointer. -/
  kept : Keeps [14, 46, 47] u r
  /-- The direction flag is clear. -/
  df : Forward u
  /-- The saved frame pointer. -/
  frame : readLE heap (r 4 - 8#64) 8 = r 5
  /-- The saved address of the slice. -/
  ptr : readLE heap (r 4 + 16#64) 8 = r 3
  /-- The saved length of the slice. -/
  size : readLE heap (r 4 + 24#64) 8 = 0#64
  /-- The saved capacity of the slice. -/
  cap : readLE heap (r 4 + 32#64) 8 = 20#64
  /-- The memory that differs. -/
  changes : Changes (sums r) m heap

end BtcLean.Impl.ISA.X86.GoRipemd160
