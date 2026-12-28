import BtcLean.Impl.ISA.BlockImages.BtcdBestRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Part

/-!
  # The parts of verifyReorganizationValidity in btcd on RV64

  The function has 2772 bytes. The parts leave out the code for errors that cannot happen:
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
def verifyStartBytes : Array (BitVec 8) := bytes! btcdRV64BestVerify 0 178

/-- The bytes of the test of the fork. -/
def verifyForkBytes : Array (BitVec 8) := bytes! btcdRV64BestVerify 260 366

/-- The bytes that create the slices and the view. -/
def verifySlicesBytes : Array (BitVec 8) := bytes! btcdRV64BestVerify 470 722

/-- The bytes that load a block to detach. -/
def verifyLoadBytes : Array (BitVec 8) := bytes! btcdRV64BestVerify 722 936

/-- The bytes that compare its hash and look up its coins. -/
def verifyFetchBytes : Array (BitVec 8) := bytes! btcdRV64BestVerify 936 1040

/-- The bytes that load the coins that the block has spent. -/
def verifySpentBytes : Array (BitVec 8) := bytes! btcdRV64BestVerify 1040 1198

/-- The bytes that store the results and remove the block from the view. -/
def verifyUndoBytes : Array (BitVec 8) := bytes! btcdRV64BestVerify 1198 1508

/-- The bytes that load a block to attach. -/
def verifyAttachBytes : Array (BitVec 8) := bytes! btcdRV64BestVerify 1780 1972

/-- The bytes that check it. -/
def verifyCheckBytes : Array (BitVec 8) := bytes! btcdRV64BestVerify 1972 2278

/-- The bytes that mark an invalid block. -/
def verifyMarkBytes : Array (BitVec 8) := bytes! btcdRV64BestVerify 2278 2332

/-- The bytes of the return with the loaded blocks. -/
def verifyDoneBytes : Array (BitVec 8) := bytes! btcdRV64BestVerify 2422 2454

/-- The bytes that mark the blocks above an invalid one and return the error. -/
def verifyAboveBytes : Array (BitVec 8) := bytes! btcdRV64BestVerify 2454 2554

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
  | .fork => ⟨0x2e028c#64, verifyForkBytes⟩
  | .slices => ⟨0x2e035e#64, verifySlicesBytes⟩
  | .load => ⟨0x2e045a#64, verifyLoadBytes⟩
  | .fetch => ⟨0x2e0530#64, verifyFetchBytes⟩
  | .spent => ⟨0x2e0598#64, verifySpentBytes⟩
  | .undo => ⟨0x2e0636#64, verifyUndoBytes⟩
  | .attach => ⟨0x2e087c#64, verifyAttachBytes⟩
  | .check => ⟨0x2e093c#64, verifyCheckBytes⟩
  | .mark => ⟨0x2e0a6e#64, verifyMarkBytes⟩
  | .done => ⟨0x2e0afe#64, verifyDoneBytes⟩
  | .above => ⟨0x2e0b1e#64, verifyAboveBytes⟩

set_option maxRecDepth 65536 in
/-- The parts are loaded with the function. -/
theorem verify_parts {p : Permissions} {m : Memory} (code : Linked p BtcdBestRV64.image m) :
    Linked p VerifyPart.image m := fun k => by
  have whole := code .bestVerify
  cases k
  · exact loaded_part whole 0 rfl rfl rfl (by decide)
  · exact loaded_part whole 260 rfl rfl rfl (by decide)
  · exact loaded_part whole 470 rfl rfl rfl (by decide)
  · exact loaded_part whole 722 rfl rfl rfl (by decide)
  · exact loaded_part whole 936 rfl rfl rfl (by decide)
  · exact loaded_part whole 1040 rfl rfl rfl (by decide)
  · exact loaded_part whole 1198 rfl rfl rfl (by decide)
  · exact loaded_part whole 1780 rfl rfl rfl (by decide)
  · exact loaded_part whole 1972 rfl rfl rfl (by decide)
  · exact loaded_part whole 2278 rfl rfl rfl (by decide)
  · exact loaded_part whole 2422 rfl rfl rfl (by decide)
  · exact loaded_part whole 2454 rfl rfl rfl (by decide)

end BtcLean.Impl.ISA.RV64.Chain
