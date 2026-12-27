import BtcLean.Impl.ISA.BlockImages.BtcdBlockContextAMD64
import BtcLean.Impl.ISA.RV64.Chain.Go.Constant

/-!
  # The types that btcd's NewScriptBuilder allocates on x86-64

  A call of `newobject` passes the address of a type descriptor. Its first word is the size
  of the object.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Go (Constant Given)

/-- The type descriptors are in memory. -/
structure BuilderTypes (S : Given) : Prop where
  /-- The type `scriptBuilderConfig`. -/
  config : Constant S btcdAMD64BuilderConfigTypeBase btcdAMD64BuilderConfigType
  /-- The type `ScriptBuilder`. -/
  builder : Constant S btcdAMD64BuilderTypeBase btcdAMD64BuilderType

end BtcLean.Impl.ISA.X86.Chain
