import BtcLean.Impl.ISA.RV64.Chain.Go.Program

/-!
  # The slice of the outpoints that btcd needs on RV64

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- What `findInputsToFetch` keeps of the slice of outpoints during the calls. -/
structure NeedSlice (x d : Word) (room len : Nat) (m : Memory) : Prop where
  /-- The array. -/
  data : readLE m (x + 18446744073709551544#64) 8 = d
  /-- The number of outpoints. -/
  len : readLE m (x + 18446744073709551144#64) 8 = BitVec.ofNat 64 len
  /-- The capacity. -/
  cap : readLE m (x + 18446744073709551152#64) 8 = BitVec.ofNat 64 room

end BtcLean.Impl.ISA.RV64.Chain
