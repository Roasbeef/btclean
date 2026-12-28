import BtcLean.Impl.ISA.BlockImages.BtcdAcceptRV64
import BtcLean.Impl.ISA.BlockImages.BtcdBestRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Part

/-!
  # The parts of reorganizeChain in btcd on RV64

  The function has 1272 bytes. The parts leave out the code for errors that cannot happen:
  errors of the database, lists that do not fit to the arrays and values of a wrong type.

  Checked claims:
  * `switch_parts`: the parts are loaded with the function.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.BlockImages
open Go Wide

/-- The bytes of the entry and of the first calls. -/
def switchStartBytes : Array (BitVec 8) := bytes! btcdRV64BestReorganize 0 86

/-- The bytes that create the view. -/
def switchViewBytes : Array (BitVec 8) := bytes! btcdRV64BestReorganize 86 266

/-- The bytes that return the error of verifyReorganizationValidity. -/
def switchErrorBytes : Array (BitVec 8) := bytes! btcdRV64BestReorganize 266 280

/-- The bytes that remove a block. -/
def switchUndoBytes : Array (BitVec 8) := bytes! btcdRV64BestReorganize 280 456

/-- The bytes that keep the fork. -/
def switchForkBytes : Array (BitVec 8) := bytes! btcdRV64BestReorganize 486 528

/-- The bytes that connect a block. -/
def switchRedoBytes : Array (BitVec 8) := bytes! btcdRV64BestReorganize 528 680

/-- The bytes that return the error of connectTransactions. -/
def switchMissingBytes : Array (BitVec 8) := bytes! btcdRV64BestReorganize 690 700

/-- The bytes that log the fork. -/
def switchForkLogBytes : Array (BitVec 8) := bytes! btcdRV64BestReorganize 700 878

/-- The bytes that log the old tip. -/
def switchOldLogBytes : Array (BitVec 8) := bytes! btcdRV64BestReorganize 878 1032

/-- The bytes that log the new tip and return. -/
def switchNewLogBytes : Array (BitVec 8) := bytes! btcdRV64BestReorganize 1032 1222

/-- The parts of reorganizeChain. -/
inductive SwitchPart where
  /-- It has the entry and the first calls. -/
  | start
  /-- It creates the view. -/
  | view
  /-- It returns the error of verifyReorganizationValidity. -/
  | error
  /-- It removes a block. -/
  | undo
  /-- It keeps the fork. -/
  | fork
  /-- It connects a block. -/
  | redo
  /-- It returns the error of connectTransactions. -/
  | missing
  /-- It logs the fork. -/
  | forkLog
  /-- It logs the old tip. -/
  | oldLog
  /-- It logs the new tip and returns. -/
  | newLog
  /-- The jump to `convTnoptr`. -/
  | flatJump

/-- The image of each part. -/
def SwitchPart.image : SwitchPart → CodeImage
  | .start => ⟨0x2dfc90#64, switchStartBytes⟩
  | .view => ⟨0x2dfce6#64, switchViewBytes⟩
  | .error => ⟨0x2dfd9a#64, switchErrorBytes⟩
  | .undo => ⟨0x2dfda8#64, switchUndoBytes⟩
  | .fork => ⟨0x2dfe76#64, switchForkBytes⟩
  | .redo => ⟨0x2dfea0#64, switchRedoBytes⟩
  | .missing => ⟨0x2dff42#64, switchMissingBytes⟩
  | .forkLog => ⟨0x2dff4c#64, switchForkLogBytes⟩
  | .oldLog => ⟨0x2dfffe#64, switchOldLogBytes⟩
  | .newLog => ⟨0x2ea610#64, switchNewLogBytes⟩
  | .flatJump => ⟨btcdRV64ConvTFlatJumpBase, btcdRV64ConvTFlatJump⟩

set_option maxRecDepth 65536 in
/-- The parts are loaded with the function. -/
theorem switch_parts {p : Permissions} {m : Memory} (code : Linked p BtcdBestRV64.image m)
    (accept : Linked p BtcdAcceptRV64.image m) : Linked p SwitchPart.image m := fun k => by
  have whole := code .bestReorganize
  cases k
  · exact loaded_part whole 0 rfl rfl rfl (by decide)
  · exact loaded_part whole 86 rfl rfl rfl (by decide)
  · exact loaded_part whole 266 rfl rfl rfl (by decide)
  · exact loaded_part whole 280 rfl rfl rfl (by decide)
  · exact loaded_part whole 486 rfl rfl rfl (by decide)
  · exact loaded_part whole 528 rfl rfl rfl (by decide)
  · exact loaded_part whole 690 rfl rfl rfl (by decide)
  · exact loaded_part whole 700 rfl rfl rfl (by decide)
  · exact loaded_part whole 878 rfl rfl rfl (by decide)
  · exact loaded_part whole 1032 rfl rfl rfl (by decide)
  · exact accept .convTFlatJump

end BtcLean.Impl.ISA.RV64.Chain
