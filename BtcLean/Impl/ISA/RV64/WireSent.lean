import BtcLean.Impl.ISA.GoSink
import BtcLean.Impl.ISA.RV64.GoEnter
import BtcLean.Impl.ISA.RV64.WireSpot

/-!
  # The result of a serializer routine without a caller's buffer on RV64

  The routines around the wire writers get their buffers from the runtime.
  Their callers see only the digest change.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV

/-- The state `t` after the call in the state `s` returned. The digest holds
`msg`, and the routine used `n` spill bytes. -/
structure Sent (p : Permissions) (H : GoHeap) (S : Spot) (n cost : Nat) (msg : List UInt8)
    (s t : State) : Prop where
  /-- Execution is at the return link, with the caller's stack pointer and
  goroutine. -/
  back : t.pc = s.regs 1 ∧ t.regs 2 = S.sp ∧ t.regs 27 = S.g
  /-- The error is nil. -/
  ok : t.regs 10 = 0
  /-- The digest holds the message. -/
  stream : ShaStream.At t.mem S.d msg
  /-- Only the digest and the spill slots change, and at most the cost is taken
  from the heap. -/
  effect : GoEffect p writerAssert H S.sp [(S.d, 120), (S.sp + 8, n)] cost s.mem t.mem

end BtcLean.Impl.ISA.RV64.Wire
