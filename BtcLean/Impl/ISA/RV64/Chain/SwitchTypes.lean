import BtcLean.Impl.ISA.BlockImages.BtcdBestRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Constant

/-!
  # The type descriptors of a reorganization

  The runtime reads the size of a new object from its type.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.ISA.BlockImages
open Go

/-- The types of the objects that verifyReorganizationValidity creates. -/
structure SwitchTypes (S : Given) : Prop where
  /-- A pointer to a block. -/
  block : Constant S btcdRV64BlockPointerTypeBase btcdRV64BlockPointerType
  /-- A slice of spent coins. -/
  spent : Constant S btcdRV64SpentListTypeBase btcdRV64SpentListType
  /-- An error. -/
  error : Constant S btcdRV64ErrorTypeBase btcdRV64ErrorType
  /-- The closure that loads a block. -/
  load : Constant S btcdRV64LoadClosureTypeBase btcdRV64LoadClosureType
  /-- The closure that loads the coins that a block has spent. -/
  undo : Constant S btcdRV64SpentClosureTypeBase btcdRV64SpentClosureType
  /-- A view of the coins. -/
  view : Constant S btcdRV64ViewpointTypeBase btcdRV64ViewpointType

end BtcLean.Impl.ISA.RV64.Chain
