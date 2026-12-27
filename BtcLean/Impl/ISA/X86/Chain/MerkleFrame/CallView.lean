import BtcLean.Impl.ISA.X86.Wide.Tactic

/-!
  # A call on x86-64 in the registers of RV64

  Some facts about a call only speak of its arguments and of the stack pointer. The RV64 proofs
  state them with the registers of RV64. The same facts hold for a call on x86-64 if the
  registers are renamed. This file gives the names.

  Checked claims:
  * `view_stack`: the 4320 bytes below the stack pointer of the caller.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

variable {r : Nat → Word}

/-- The arguments of a call at the start of the function, in the registers of RV64. There the
stack pointer is the one of the caller. Here the call has stored the return address, so it is
8 bytes higher. -/
def callView (r : Nat → Word) : Nat → Word
  | 2 => r 4 + 8#64
  | 10 => r 7
  | 11 => r 6
  | 12 => r 2
  | _ => 0#64

/-- The stack of the call. It starts with the return address. -/
theorem view_stack : callView r 2 - 4320#64 = r 4 - 4312#64 := by
  change r 4 + 8#64 - 4320#64 = _
  bv_omega

end BtcLean.Impl.ISA.X86.Chain
