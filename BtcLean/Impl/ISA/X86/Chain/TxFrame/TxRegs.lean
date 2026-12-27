import BtcLean.Impl.ISA.X86.Wide.Tactic

/-!
  # The type `TxRegs`

  This type belongs to `TxFrame.lean`:
  the frame of CheckTransaction in Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open Wide

/-- The registers that the function keeps after its first instructions. -/
structure TxRegs (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 264#64
  /-- The state. -/
  u12 : u 12 = r 6
  /-- The direction flag is clear. -/
  df : Forward u

end BtcLean.Impl.ISA.X86.Chain
