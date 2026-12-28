import BtcLean.Impl.ISA.RV64.GoSha256.Program
import BtcLean.Impl.ISA.ShaStream

/-!
  # The copy of the digest in btcd's Sum on RV64

  Checked claims:
  * The record names what holds at the call of checkSum.
-/

namespace BtcLean.Impl.ISA.RV64.GoSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic

/-- The state at the call of checkSum. -/
structure CopyStage (p : Permissions) (m : Memory) (r : Nat → Word) (msg : List UInt8)
    (u : Nat → Word) (heap : Memory) : Prop where
  /-- The program is in memory. -/
  prog : Program p heap
  /-- The stack pointer. -/
  top : u 2 = r 2 - 224#64
  /-- The goroutine. -/
  routine : u 27 = r 27
  /-- The address behind the call. -/
  back : u 1 = 4179440#64
  /-- The digest in the frame. -/
  digest : u 10 = r 2 - 144#64
  /-- The saved return address. -/
  link : readLE heap (r 2 - 224#64) 8 = r 1
  /-- The saved address of the slice. -/
  ptr : readLE heap (r 2 + 16#64) 8 = r 11
  /-- The saved length of the slice. -/
  size : readLE heap (r 2 + 24#64) 8 = r 12
  /-- The saved capacity of the slice. -/
  cap : readLE heap (r 2 + 32#64) 8 = r 13
  /-- The digest covers the message. -/
  stream : ShaStream.At heap (r 2 - 144#64) msg
  /-- The memory that differs. -/
  changes : Changes [(r 2 - 528#64, 528), (r 2 + 8#64, 32), (r 27 + 216#64, 1)] m heap

end BtcLean.Impl.ISA.RV64.GoSha256
