import BtcLean.Impl.ISA.RV64.WirePen

/-!
  # The return of a wire writer on RV64

  A wire writer appends its bytes to the digest and returns a nil error. It
  may use the buffer and its spill slots, and it leaves everything else alone.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV (Memory State)

/-- The state after a writer returns. The digest then holds `msg`. -/
structure Wrote (p : Permissions) (H : GoHeap) (S : Spot) (n cost : Nat) (msg : List UInt8)
    (s t : State) : Prop where
  /-- Execution is at the return link, with the caller's stack pointer and
  goroutine. -/
  back : t.pc = s.regs 1 ∧ t.regs 2 = S.sp ∧ t.regs 27 = S.g
  /-- The error is nil. -/
  ok : t.regs 10 = 0
  /-- The digest holds the message. -/
  stream : ShaStream.At t.mem S.d msg
  /-- Only the listed ranges change, and at most the cost is taken from the
  heap. -/
  effect : GoEffect p writerAssert H S.sp (S.marks n) cost s.mem t.mem

end BtcLean.Impl.ISA.RV64.Wire
