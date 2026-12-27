import BtcLean.Impl.ISA.X86.Chain.Ruled

/-!
  # The type `Regs`

  This type belongs to `Frame.lean`:
  the frame of CheckWitnessMalleation of Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckWitness

open BtcLean.Impl.Btcd.RiscV (Word)
open Wide

/-- The registers that the function keeps after its first instructions. -/
structure Regs (r u : Nat → Word) : Prop where
  /-- The state. -/
  u3 : u 3 = r 2
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 328#64
  /-- The block. -/
  u5 : u 5 = r 7
  /-- The direction flag is clear. -/
  df : Forward u

end BtcLean.Impl.ISA.X86.Chain.CheckWitness
