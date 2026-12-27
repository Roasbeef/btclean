import BtcLean.Impl.ISA.BlockImages.BtcdContextRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Constant

/-!
  # The types of the arguments of a log line in btcd

  A call of `Debugf` passes its arguments as an array of interface values. The
  caller allocates it with `newobject`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.ISA.BlockImages
open Go

/-- The type descriptors are in memory. -/
structure LogTypes (S : Given) : Prop where
  /-- The type `[1]interface {}`. -/
  one : Constant S btcdRV64OneValueTypeBase btcdRV64OneValueType
  /-- The type `[2]interface {}`. -/
  two : Constant S btcdRV64TwoValuesTypeBase btcdRV64TwoValuesType
  /-- The type `[3]interface {}`. -/
  three : Constant S btcdRV64ThreeValuesTypeBase btcdRV64ThreeValuesType

end BtcLean.Impl.ISA.RV64.Chain
