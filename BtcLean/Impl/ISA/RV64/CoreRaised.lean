import BtcLean.Impl.ISA.RV64.CoreHeapLibrary
import BtcLean.Impl.ISA.ThrownFlight

/-!
  # The state in which an exception is caught on RV64

  The runtime hands control to the code that catches the exception. It passes
  the header of the exception in X10.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word State)
open CoreSha (saved)

variable {p : Permissions}

/-- Control continues at `pad` with the registers `g`, and X10 holds the
header of the exception. -/
structure Raised {H : Heap (Data p)} (F : Flight H) (t : State) (pad : Word) (g : Nat → Word) :
    Prop where
  /-- The code that takes over. -/
  pc : t.pc = pad
  /-- The registers that a function keeps for its caller, and the stack
  pointer. -/
  kept : ∀ j ∈ 2 :: saved, t.regs j = g j
  /-- The handler has not started. -/
  raised : F.raised t.mem (t.regs 10)

end BtcLean.Impl.ISA.RV64.CoreSpend
