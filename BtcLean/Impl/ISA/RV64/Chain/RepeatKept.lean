import BtcLean.Impl.ISA.RV64.Chain.Go.Program

/-!
  # The stack frame of btcd's checkBIP0030 on RV64

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- What the function keeps on its stack and in its arguments. -/
structure RepeatKept (u : Nat → Word) (len : Nat) (p c : Word) (m : Memory) : Prop where
  /-- The return address. -/
  back : readLE m (u 2 + 18446744073709551296#64) 8 = u 1
  /-- The BlockChain. -/
  chain : readLE m (u 2 + 8#64) 8 = u 10
  /-- The view. -/
  view : readLE m (u 2 + 32#64) 8 = u 13
  /-- The number of transactions. -/
  count : readLE m (u 2 + 18446744073709551528#64) 8 = BitVec.ofNat 64 len
  /-- The map of the view. -/
  map : readLE m (u 13) 8 = p
  /-- The coin cache. -/
  cache : readLE m (u 10 + 184#64) 8 = c

end BtcLean.Impl.ISA.RV64.Chain
