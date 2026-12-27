import BtcLean.Impl.ISA.X86.Wide.Tactic

/-!
  # The type `Regs`

  This type belongs to `Frame.lean`:
  the frame of CheckBlock in Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckBlock

open BtcLean.Impl.Btcd.RiscV (Word)
open Wide

/-- The registers that the function keeps after its first instructions. -/
structure Regs (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 344#64
  /-- The state. -/
  u5 : u 5 = r 6
  /-- The direction flag is clear. -/
  df : Forward u

end BtcLean.Impl.ISA.X86.Chain.CheckBlock
