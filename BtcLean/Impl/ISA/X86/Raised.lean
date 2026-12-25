import BtcLean.Impl.ISA.ThrownFlight
import BtcLean.Impl.ISA.X86.HeapLibrary

/-!
  # The state in which an exception is caught on x86-64

  The runtime hands control to the code that catches the exception. It passes
  the header of the exception in RAX.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64 (Permissions)

variable {p : Permissions}

/-- Control continues at `pad` with the registers `g`, and RAX holds the
header of the exception. -/
structure Raised {H : Heap (Data p)} (F : Flight H) (s t : State) (pad : Word)
    (g : Nat → Word) : Prop where
  /-- The code that takes over. -/
  pc : t.pc = pad
  /-- The registers that a function keeps for its caller, and the stack
  pointer. -/
  kept : ∀ j ∈ [3, 4, 5, 12, 13, 14, 15], t.regs j = g j
  /-- The thread base is unchanged. -/
  tls : t.fsBase = s.fsBase
  /-- The direction flag is clear. -/
  direction : t.directionFlag = false
  /-- The handler has not started. -/
  raised : F.raised t.mem (t.regs 0)

end BtcLean.Impl.ISA.X86
