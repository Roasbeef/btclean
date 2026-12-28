import BtcLean.Impl.ISA.X86.GoSha256.Program

/-!
  # The state of Sum when it has the hash on x86-64

  Checked claims:
  * The record names what the last part of Sum needs.
-/

namespace BtcLean.Impl.ISA.X86.GoSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core.Sha (slice)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The state behind the call of checkSum in Sum. The hash is in a buffer of
the frame. -/
structure SumStage (p : Permissions) (m : Memory) (r : Nat → Word) (msg : List UInt8)
    (u : Nat → Word) (heap : Memory) : Prop where
  /-- The program is in memory. -/
  prog : Program p heap
  /-- The stack pointer. -/
  top : u 4 = r 4 - 224#64
  /-- The kept registers without the frame pointer. -/
  kept : Keeps [14, 46, 47] u r
  /-- The direction flag is clear. -/
  df : Forward u
  /-- The saved frame pointer. -/
  frame : readLE heap (r 4 - 8#64) 8 = r 5
  /-- The saved address of the slice. -/
  ptr : readLE heap (r 4 + 16#64) 8 = r 3
  /-- The saved length of the slice. -/
  size : readLE heap (r 4 + 24#64) 8 = r 1
  /-- The saved capacity of the slice. -/
  cap : readLE heap (r 4 + 32#64) 8 = r 7
  /-- The hash. -/
  hash : slice heap (r 4 - 184#64) 32 = Sha256.sha256 msg
  /-- The memory that differs. -/
  changes : Changes [(r 4 - 864#64, 864), (r 4 + 8#64, 32), (r 14 + 216#64, 1)] m heap

end BtcLean.Impl.ISA.X86.GoSha256
