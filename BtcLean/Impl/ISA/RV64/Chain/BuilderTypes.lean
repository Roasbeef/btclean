import BtcLean.Impl.ISA.BlockImages.BtcdBlockContextRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Constant

/-!
  # The types that btcd's NewScriptBuilder allocates

  A call of `newobject` passes the address of a type descriptor. Its first word is the size
  of the object.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.ISA.BlockImages
open Go

/-- The type descriptors are in memory. -/
structure BuilderTypes (S : Given) : Prop where
  /-- The type `scriptBuilderConfig`. -/
  config : Constant S btcdRV64BuilderConfigTypeBase btcdRV64BuilderConfigType
  /-- The type `ScriptBuilder`. -/
  builder : Constant S btcdRV64BuilderTypeBase btcdRV64BuilderType

end BtcLean.Impl.ISA.RV64.Chain
