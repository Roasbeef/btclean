import BtcLean.Impl.ISA.RV64.WireArgs
import BtcLean.Impl.ISA.RV64.WireDesk

/-!
  # Between two parts of the transaction serializer on RV64

  btcEncode writes the version, the inputs, the outputs and the lock time.
  Between these parts it relies on its saved arguments and on the marker flag.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV

/-- The state of the serializer after it has written the message `msg`. -/
structure Hold (p : Permissions) (H : GoHeap) (S : Spot) (link : Word) (first : Memory)
    (tx : Word) (msg : List UInt8) (s : State) : Prop where
  /-- The stack pointer. -/
  stack : s.regs 2 = S.sp
  /-- The goroutine. -/
  thread : s.regs 27 = S.g
  /-- The saved arguments. -/
  args : Args S tx s.mem
  /-- No marker was written. -/
  flag : readLE s.mem (S.sp + 96) 8 = 0
  /-- The facts of the frame. -/
  desk : Desk p H S 112 56 link first 0 msg s.mem

end BtcLean.Impl.ISA.RV64.Wire
