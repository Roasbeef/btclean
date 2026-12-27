import BtcLean.Impl.ISA.RV64.Chain.Go.Program

/-!
  # The stack frame of btcd's functions for the cost of the signature checks on RV64

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- What the function keeps on its stack. -/
structure CostKept (u : Nat → Word) (p : Word) (m : Memory) : Prop where
  /-- The return address. -/
  back : readLE m (u 2 + 18446744073709551376#64) 8 = u 1
  /-- The transaction. -/
  tx : readLE m (u 2 + 8#64) 8 = u 10
  /-- The view. -/
  view : readLE m (u 2 + 24#64) 8 = u 12
  /-- The map of the view. -/
  map : readLE m (u 12) 8 = p

end BtcLean.Impl.ISA.RV64.Chain
