import BtcLean.Impl.ISA.RV64.Chain.Go.Program

/-!
  # The stack frame of btcd's fetchUtxos on RV64

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- What the function keeps on its stack. -/
structure MissKept (u : Nat → Word) (len : Nat) (p : Word) (m : Memory) : Prop where
  /-- The return address. -/
  back : readLE m (u 2 + 18446744073709551456#64) 8 = u 1
  /-- The view. -/
  view : readLE m (u 2 + 8#64) 8 = u 10
  /-- The cache. -/
  cache : readLE m (u 2 + 16#64) 8 = u 11
  /-- The array of the outpoints. -/
  list : readLE m (u 2 + 24#64) 8 = u 12
  /-- Their number. -/
  count : readLE m (u 2 + 32#64) 8 = BitVec.ofNat 64 len
  /-- The map of the view. -/
  map : readLE m (u 10) 8 = p

end BtcLean.Impl.ISA.RV64.Chain
