import BtcLean.Impl.ISA.X86.Chain.Go.Program

/-!
  # The stack frame of btcd's functions for the cost of the signature checks on x86-64

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- What the function keeps on its stack. -/
structure CostKept (u : Nat → Word) (p : Word) (m : Memory) : Prop where
  /-- The transaction. -/
  tx : readLE m (u 4 + 8#64) 8 = u 0
  /-- The view. -/
  view : readLE m (u 4 + 24#64) 8 = u 1
  /-- The map of the view. -/
  map : readLE m (u 1) 8 = p

end BtcLean.Impl.ISA.X86.Chain
