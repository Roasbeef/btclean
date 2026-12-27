import BtcLean.Impl.ISA.BlockImages.BtcdContextAMD64
import BtcLean.Impl.ISA.RV64.Chain.Go.Constant

/-!
  # The types of the arguments of a log line in btcd

  A call of `Debugf` passes its arguments as an array of interface values. The
  caller allocates it with `newobject`.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Go (Constant Given)

/-- The type descriptors are in memory. -/
structure LogTypes (S : Given) : Prop where
  /-- The type `[1]interface {}`. -/
  one : Constant S btcdAMD64OneValueTypeBase btcdAMD64OneValueType
  /-- The type `[2]interface {}`. -/
  two : Constant S btcdAMD64TwoValuesTypeBase btcdAMD64TwoValuesType
  /-- The type `[3]interface {}`. -/
  three : Constant S btcdAMD64ThreeValuesTypeBase btcdAMD64ThreeValuesType

end BtcLean.Impl.ISA.X86.Chain
