import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
  # The type `Regs`

  This type belongs to `Frame.lean`:
  the frame of ContextualCheckBlock of Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word)
open Wide

/-- The registers that the function keeps after its first instructions. RBX holds `n`, which is
the height of the block until the end of the check for it. -/
structure Regs (n : Word) (r u : Nat → Word) : Prop where
  /-- The height at first. -/
  u3 : u 3 = n
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 808#64
  /-- The state. -/
  u5 : u 5 = r 6
  /-- The block. -/
  u12 : u 12 = r 7
  /-- The direction flag is clear. -/
  df : Forward u

end BtcLean.Impl.ISA.X86.Chain.ContextBlock
