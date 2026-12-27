import BtcLean.Impl.ISA.BlockImages.BtcdBestAMD64
import BtcLean.Impl.ISA.RV64.Chain.Go.Constant

/-!
  # The type descriptors of a reorganization on x86-64

  The runtime reads the size of a new object from its type.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Go (Constant Given)

/-- The types of the objects that verifyReorganizationValidity creates. -/
structure SwitchTypes (S : Given) : Prop where
  /-- A pointer to a block. -/
  block : Constant S btcdAMD64BlockPointerTypeBase btcdAMD64BlockPointerType
  /-- A slice of spent coins. -/
  spent : Constant S btcdAMD64SpentListTypeBase btcdAMD64SpentListType
  /-- An error. -/
  error : Constant S btcdAMD64ErrorTypeBase btcdAMD64ErrorType
  /-- The closure that loads a block. -/
  load : Constant S btcdAMD64LoadClosureTypeBase btcdAMD64LoadClosureType
  /-- The closure that loads the coins that a block has spent. -/
  undo : Constant S btcdAMD64SpentClosureTypeBase btcdAMD64SpentClosureType
  /-- A view of the coins. -/
  view : Constant S btcdAMD64ViewpointTypeBase btcdAMD64ViewpointType

end BtcLean.Impl.ISA.X86.Chain
