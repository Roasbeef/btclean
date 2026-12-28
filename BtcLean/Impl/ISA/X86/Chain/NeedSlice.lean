import BtcLean.Impl.ISA.X86.Chain.BtcdNeedPlaces

/-!
  # The slice of outpoints of btcd's findInputsToFetch on x86-64

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- What the function keeps of the slice of outpoints during the calls. -/
structure NeedSlice (x d : Word) (room len : Nat) (m : Memory) : Prop where
  /-- The array. -/
  data : readLE m (x + 18446744073709551536#64) 8 = d
  /-- The number of outpoints. -/
  len : readLE m (x + 18446744073709551136#64) 8 = BitVec.ofNat 64 len
  /-- The capacity. -/
  cap : readLE m (x + 18446744073709551144#64) 8 = BitVec.ofNat 64 room

end BtcLean.Impl.ISA.X86.Chain
