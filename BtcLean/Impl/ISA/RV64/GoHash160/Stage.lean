import BtcLean.Impl.ISA.RV64.GoHash160.Call

/-!
  # The state inside btcd's Hash160 on RV64

  Checked claims:
  * The record names the registers and the memory between two calls.
-/

namespace BtcLean.Impl.ISA.RV64.GoHash160

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open Wide

/-- The state after the entry of Hash160. -/
structure Stage (p : Permissions) (m : Memory) (r : Nat → Word) (u : Nat → Word)
    (heap : Memory) : Prop where
  /-- The program is in memory. -/
  prog : Program p heap
  /-- The stack pointer. -/
  top : u 2 = r 2 - 120#64
  /-- The goroutine. -/
  routine : u 27 = r 27
  /-- The saved return address. -/
  link : readLE heap (r 2 - 120#64) 8 = r 1
  /-- The memory that differs. -/
  changes : Changes [(r 2 - 840#64, 840), (r 2 + 8#64, 32), (r 27 + 216#64, 1)] m heap

end BtcLean.Impl.ISA.RV64.GoHash160
