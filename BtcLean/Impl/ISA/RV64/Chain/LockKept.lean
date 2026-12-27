import BtcLean.Impl.ISA.RV64.Chain.Go.Program

/-!
  # The stack frame of btcd's calcSequenceLock on RV64

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- What the function keeps on its stack. -/
structure LockKept (u : Nat → Word) (a : Word) (p : Word) (len : Nat) (m : Memory) : Prop where
  /-- The return address. -/
  back : readLE m (u 2 + 18446744073709551392#64) 8 = u 1
  /-- The block. -/
  node : readLE m (u 2 + 16#64) 8 = u 11
  /-- The transaction. -/
  tx : readLE m (u 2 + 24#64) 8 = u 12
  /-- The view. -/
  view : readLE m (u 2 + 32#64) 8 = u 13
  /-- The lock. -/
  lock : readLE m (u 2 + 18446744073709551520#64) 8 = a
  /-- The number of inputs. -/
  count : readLE m (u 2 + 18446744073709551496#64) 8 = BitVec.ofNat 64 len
  /-- The map of the view. -/
  map : readLE m (u 13) 8 = p

end BtcLean.Impl.ISA.RV64.Chain
