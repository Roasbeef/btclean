import BtcLean.Impl.ISA.RV64.GoRipemd160.SumCall

/-!
  # The frame of the Sum method of btcd's RIPEMD-160 digest on RV64

  Checked claims:
  * The record names what holds in every part of the function.
-/

namespace BtcLean.Impl.ISA.RV64.GoRipemd160

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic

/-- The state after the entry of Sum. -/
structure SumFrame (p : Permissions) (m : Memory) (r : Nat → Word) (u : Nat → Word)
    (heap : Memory) : Prop where
  /-- The program is in memory. -/
  prog : Program p heap
  /-- The stack pointer. -/
  top : u 2 = r 2 - 288#64
  /-- The goroutine. -/
  routine : u 27 = r 27
  /-- The saved return address. -/
  link : readLE heap (r 2 - 288#64) 8 = r 1
  /-- The saved address of the slice. -/
  ptr : readLE heap (r 2 + 16#64) 8 = r 11
  /-- The saved length of the slice. -/
  size : readLE heap (r 2 + 24#64) 8 = 0#64
  /-- The saved capacity of the slice. -/
  cap : readLE heap (r 2 + 32#64) 8 = 20#64
  /-- The memory that differs. -/
  changes : Changes (sums r) m heap

end BtcLean.Impl.ISA.RV64.GoRipemd160
