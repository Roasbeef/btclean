import BtcLean.Impl.ISA.RV64.WideBlock

/-!
  # The relative lock time of a transaction in btcd's memory on RV64

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- The structure at `a` has the pair of a height and a time. -/
structure SequenceLockAt (m : Memory) (a : Word) (pair : Int × Int) : Prop where
  /-- The time. -/
  time : readLE m a 8 = BitVec.ofInt 64 pair.2
  /-- The height. -/
  height : BitVec.signExtend 64 (BitVec.setWidth 32 (readLE m (a + 8#64) 4)) =
    BitVec.ofInt 64 pair.1

end BtcLean.Impl.ISA.RV64.Chain
