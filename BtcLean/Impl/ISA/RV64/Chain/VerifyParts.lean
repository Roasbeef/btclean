import BtcLean.Impl.ISA.BlockImages.BtcdBestRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Part

/-!
  # The parts of verifyReorganizationValidity in btcd on RV64

  The function has 2584 bytes. The parts leave out the code for errors that cannot happen:
  errors of the database, lists that do not belong to the best chain and values of a wrong
  type.

  Checked claims:
  * `verify_parts`: the parts are loaded with the function.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.BlockImages
open Go Wide

/-- The bytes of the entry and of the test of the first block to detach. -/
def verifyStartBytes : Array (BitVec 8) := bytes! btcdRV64BestVerify 0 182

/-- The bytes of the test of the fork. -/
def verifyForkBytes : Array (BitVec 8) := bytes! btcdRV64BestVerify 266 372

/-- The bytes that create the slices and the view. -/
def verifySlicesBytes : Array (BitVec 8) := bytes! btcdRV64BestVerify 478 730

/-- The bytes that load a block to detach. -/
def verifyLoadBytes : Array (BitVec 8) := bytes! btcdRV64BestVerify 730 944

/-- The bytes that compare its hash and look up its coins. -/
def verifyFetchBytes : Array (BitVec 8) := bytes! btcdRV64BestVerify 944 1048

/-- The bytes that load the coins that the block has spent. -/
def verifySpentBytes : Array (BitVec 8) := bytes! btcdRV64BestVerify 1048 1206

/-- The bytes that store the results and remove the block from the view. -/
def verifyUndoBytes : Array (BitVec 8) := bytes! btcdRV64BestVerify 1206 1516

/-- The bytes that load a block to attach. -/
def verifyAttachBytes : Array (BitVec 8) := bytes! btcdRV64BestVerify 1798 1990

/-- The bytes that check it. -/
def verifyCheckBytes : Array (BitVec 8) := bytes! btcdRV64BestVerify 1990 2204

/-- The bytes that mark an invalid block. -/
def verifyMarkBytes : Array (BitVec 8) := bytes! btcdRV64BestVerify 2204 2258

/-- The bytes of the return with the loaded blocks. -/
def verifyDoneBytes : Array (BitVec 8) := bytes! btcdRV64BestVerify 2354 2386

/-- The bytes that mark the blocks above an invalid one and return the error. -/
def verifyAboveBytes : Array (BitVec 8) := bytes! btcdRV64BestVerify 2386 2488

/-- The parts of verifyReorganizationValidity. -/
inductive VerifyPart where
  /-- It has the entry and the test of the first block to detach. -/
  | start
  /-- It has the test of the fork. -/
  | fork
  /-- It creates the slices and the view. -/
  | slices
  /-- It loads a block to detach. -/
  | load
  /-- It compares its hash and looks up its coins. -/
  | fetch
  /-- It loads the coins that the block has spent. -/
  | spent
  /-- It stores the results and removes the block from the view. -/
  | undo
  /-- It loads a block to attach. -/
  | attach
  /-- It checks this block. -/
  | check
  /-- It marks an invalid block. -/
  | mark
  /-- It returns the loaded blocks. -/
  | done
  /-- It marks the blocks above an invalid one and returns the error. -/
  | above

/-- The image of each part. -/
def VerifyPart.image : VerifyPart → CodeImage
  | .start => ⟨0x2e0188#64, verifyStartBytes⟩
  | .fork => ⟨0x2e0292#64, verifyForkBytes⟩
  | .slices => ⟨0x2e0366#64, verifySlicesBytes⟩
  | .load => ⟨0x2e0462#64, verifyLoadBytes⟩
  | .fetch => ⟨0x2e0538#64, verifyFetchBytes⟩
  | .spent => ⟨0x2e05a0#64, verifySpentBytes⟩
  | .undo => ⟨0x2e063e#64, verifyUndoBytes⟩
  | .attach => ⟨0x2e088e#64, verifyAttachBytes⟩
  | .check => ⟨0x2e094e#64, verifyCheckBytes⟩
  | .mark => ⟨0x2e0a24#64, verifyMarkBytes⟩
  | .done => ⟨0x2e0aba#64, verifyDoneBytes⟩
  | .above => ⟨0x2e0ada#64, verifyAboveBytes⟩

set_option maxRecDepth 65536 in
/-- The parts are loaded with the function. -/
theorem verify_parts {p : Permissions} {m : Memory} (code : Linked p BtcdBestRV64.image m) :
    Linked p VerifyPart.image m := fun k => by
  have whole := code .bestVerify
  cases k
  · exact loaded_part whole 0 rfl rfl rfl (by decide)
  · exact loaded_part whole 266 rfl rfl rfl (by decide)
  · exact loaded_part whole 478 rfl rfl rfl (by decide)
  · exact loaded_part whole 730 rfl rfl rfl (by decide)
  · exact loaded_part whole 944 rfl rfl rfl (by decide)
  · exact loaded_part whole 1048 rfl rfl rfl (by decide)
  · exact loaded_part whole 1206 rfl rfl rfl (by decide)
  · exact loaded_part whole 1798 rfl rfl rfl (by decide)
  · exact loaded_part whole 1990 rfl rfl rfl (by decide)
  · exact loaded_part whole 2204 rfl rfl rfl (by decide)
  · exact loaded_part whole 2354 rfl rfl rfl (by decide)
  · exact loaded_part whole 2386 rfl rfl rfl (by decide)

end BtcLean.Impl.ISA.RV64.Chain
