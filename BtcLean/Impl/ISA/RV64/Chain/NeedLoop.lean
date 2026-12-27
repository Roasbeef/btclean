import BtcLean.Impl.ISA.RV64.Chain.Go.Program

/-!
  # What btcd's findInputsToFetch keeps for the loop over the inputs on RV64

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- What the function keeps for its loops: the transaction and the input at which it looks. The
pointer to the input is at `y`. -/
structure NeedLoop (x a : Word) (len i count j : Nat) (y : Word) (m : Memory) : Prop where
  /-- The number of transactions without the coinbase. -/
  most : readLE m (x + 18446744073709551192#64) 8 = BitVec.ofNat 64 (len - 1)
  /-- The number of the transaction. -/
  index : readLE m (x + 18446744073709551160#64) 8 = BitVec.ofNat 64 i
  /-- The place of its pointer. -/
  place : readLE m (x + 18446744073709551560#64) 8 = a + BitVec.ofNat 64 (8 * (i + 1))
  /-- The number of its inputs. -/
  inputs : readLE m (x + 18446744073709551184#64) 8 = BitVec.ofNat 64 count
  /-- The number of the input. -/
  number : readLE m (x + 18446744073709551176#64) 8 = BitVec.ofNat 64 j
  /-- The place of its pointer. -/
  cell : readLE m (x + 18446744073709551552#64) 8 = y

end BtcLean.Impl.ISA.RV64.Chain
