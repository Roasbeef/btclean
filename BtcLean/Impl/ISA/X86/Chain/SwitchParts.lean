import BtcLean.Impl.ISA.BlockImages.BtcdBestAMD64
import BtcLean.Impl.ISA.X86.Chain.Go.Part

/-!
  # The parts of reorganizeChain in btcd on x86-64

  The function has 1710 bytes. The parts leave out the code for errors that cannot happen:
  errors of the database, lists that do not fit to the arrays and values of a wrong type.

  Checked claims:
  * `switch_parts`: the parts are loaded with the function.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open Go Wide

/-- The bytes of the entry and the first calls. -/
def switchStartBytes : Array (BitVec 8) := bytes! btcdAMD64BestReorganize 0 73

/-- The bytes that create the view. -/
def switchViewBytes : Array (BitVec 8) := bytes! btcdAMD64BestReorganize 73 293

/-- The bytes that return the error of verifyReorganizationValidity. -/
def switchErrorBytes : Array (BitVec 8) := bytes! btcdAMD64BestReorganize 293 310

/-- The bytes that remove a block. -/
def switchUndoBytes : Array (BitVec 8) := bytes! btcdAMD64BestReorganize 310 624

/-- The bytes that keep the fork. -/
def switchForkBytes : Array (BitVec 8) := bytes! btcdAMD64BestReorganize 651 703

/-- The bytes that connect a block. -/
def switchRedoBytes : Array (BitVec 8) := bytes! btcdAMD64BestReorganize 703 1018

/-- The bytes that return the error of connectTransactions. -/
def switchMissingBytes : Array (BitVec 8) := bytes! btcdAMD64BestReorganize 1027 1036

/-- The bytes that log the fork. -/
def switchForkLogBytes : Array (BitVec 8) := bytes! btcdAMD64BestReorganize 1036 1250

/-- The bytes that log the old tip. -/
def switchOldLogBytes : Array (BitVec 8) := bytes! btcdAMD64BestReorganize 1250 1413

/-- The bytes that log the new tip and return. -/
def switchNewLogBytes : Array (BitVec 8) := bytes! btcdAMD64BestReorganize 1413 1623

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

/-- The image of each part. -/
def SwitchPart.image : SwitchPart → CodeImage
  | .start => ⟨0x7a5d00#64, switchStartBytes⟩
  | .view => ⟨0x7a5d49#64, switchViewBytes⟩
  | .error => ⟨0x7a5e25#64, switchErrorBytes⟩
  | .undo => ⟨0x7a5e36#64, switchUndoBytes⟩
  | .fork => ⟨0x7a5f8b#64, switchForkBytes⟩
  | .redo => ⟨0x7a5fbf#64, switchRedoBytes⟩
  | .missing => ⟨0x7a6103#64, switchMissingBytes⟩
  | .forkLog => ⟨0x7a610c#64, switchForkLogBytes⟩
  | .oldLog => ⟨0x7a61e2#64, switchOldLogBytes⟩
  | .newLog => ⟨0x7a6285#64, switchNewLogBytes⟩

set_option maxRecDepth 65536 in
/-- The parts are loaded with the function. -/
theorem switch_parts {p : Permissions} {m : Memory} (code : Linked p BtcdBestAMD64.image m) :
    Linked p SwitchPart.image m := fun k => by
  have whole := code .bestReorganize
  cases k
  · exact loaded_part whole 0 rfl rfl (by decide)
  · exact loaded_part whole 73 rfl rfl (by decide)
  · exact loaded_part whole 293 rfl rfl (by decide)
  · exact loaded_part whole 310 rfl rfl (by decide)
  · exact loaded_part whole 651 rfl rfl (by decide)
  · exact loaded_part whole 703 rfl rfl (by decide)
  · exact loaded_part whole 1027 rfl rfl (by decide)
  · exact loaded_part whole 1036 rfl rfl (by decide)
  · exact loaded_part whole 1250 rfl rfl (by decide)
  · exact loaded_part whole 1413 rfl rfl (by decide)

end BtcLean.Impl.ISA.X86.Chain
