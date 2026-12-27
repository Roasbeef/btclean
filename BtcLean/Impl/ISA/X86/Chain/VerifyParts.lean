import BtcLean.Impl.ISA.BlockImages.BtcdBestAMD64
import BtcLean.Impl.ISA.X86.Chain.Go.Part

/-!
  # The parts of verifyReorganizationValidity in btcd on x86-64

  The function has 3877 bytes. The parts leave out the code for errors that cannot happen:
  errors of the database, lists that do not belong to the best chain and values of a wrong
  type.

  Checked claims:
  * `verify_parts`: the parts are loaded with the function.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open Go Wide

/-- The bytes of the entry and the test of the first block to detach. -/
def verifyStartBytes : Array (BitVec 8) := bytes! btcdAMD64BestVerify 0 242

/-- The bytes of the test of the fork. -/
def verifyForkBytes : Array (BitVec 8) := bytes! btcdAMD64BestVerify 392 534

/-- The bytes that create the slices and the view. -/
def verifySlicesBytes : Array (BitVec 8) := bytes! btcdAMD64BestVerify 707 987

/-- The bytes that go to the next block to detach. -/
def verifyNextBytes : Array (BitVec 8) := bytes! btcdAMD64BestVerify 987 1076

/-- The bytes that load a block to detach. -/
def verifyLoadBytes : Array (BitVec 8) := bytes! btcdAMD64BestVerify 1076 1321

/-- The bytes that compare its hash and look up its coins. -/
def verifyFetchBytes : Array (BitVec 8) := bytes! btcdAMD64BestVerify 1321 1481

/-- The bytes that load the coins that the block has spent. -/
def verifySpentBytes : Array (BitVec 8) := bytes! btcdAMD64BestVerify 1481 1689

/-- The bytes that store the results and remove the block from the view. -/
def verifyUndoBytes : Array (BitVec 8) := bytes! btcdAMD64BestVerify 1689 2137

/-- The bytes that go to the next block to attach. -/
def verifyRestBytes : Array (BitVec 8) := bytes! btcdAMD64BestVerify 2581 2698

/-- The bytes that load this block. -/
def verifyAttachBytes : Array (BitVec 8) := bytes! btcdAMD64BestVerify 2698 2904

/-- The bytes that store the block in the third array. -/
def verifyAppendBytes : Array (BitVec 8) := bytes! btcdAMD64BestVerify 2904 3057

/-- The bytes that check this block. -/
def verifyCheckBytes : Array (BitVec 8) := bytes! btcdAMD64BestVerify 3057 3269

/-- The bytes that mark an invalid block. -/
def verifyMarkBytes : Array (BitVec 8) := bytes! btcdAMD64BestVerify 3269 3376

/-- The bytes that return the loaded blocks. -/
def verifyDoneBytes : Array (BitVec 8) := bytes! btcdAMD64BestVerify 3526 3577

/-- The bytes that return an error. -/
def verifyFailBytes : Array (BitVec 8) := bytes! btcdAMD64BestVerify 3577 3627

/-- The bytes that mark the blocks above an invalid one. -/
def verifyAboveBytes : Array (BitVec 8) := bytes! btcdAMD64BestVerify 3627 3739

/-- The parts of verifyReorganizationValidity. -/
inductive VerifyPart where
  /-- It has the entry and the test of the first block to detach. -/
  | start
  /-- It has the test of the fork. -/
  | fork
  /-- It creates the slices and the view. -/
  | slices
  /-- It goes to the next block to detach. -/
  | next
  /-- It loads a block to detach. -/
  | load
  /-- It compares its hash and looks up its coins. -/
  | fetch
  /-- It loads the coins that the block has spent. -/
  | spent
  /-- It stores the results and removes the block from the view. -/
  | undo
  /-- It goes to the next block to attach. -/
  | rest
  /-- It loads this block. -/
  | attach
  /-- It stores the block in the third array. -/
  | append
  /-- It checks this block. -/
  | check
  /-- It marks an invalid block. -/
  | mark
  /-- It returns the loaded blocks. -/
  | done
  /-- It returns an error. -/
  | fail
  /-- It marks the blocks above an invalid one. -/
  | above

/-- The image of each part. -/
def VerifyPart.image : VerifyPart → CodeImage
  | .start => ⟨0x7a63c0#64, verifyStartBytes⟩
  | .fork => ⟨0x7a6548#64, verifyForkBytes⟩
  | .slices => ⟨0x7a6683#64, verifySlicesBytes⟩
  | .next => ⟨0x7a679b#64, verifyNextBytes⟩
  | .load => ⟨0x7a67f4#64, verifyLoadBytes⟩
  | .fetch => ⟨0x7a68e9#64, verifyFetchBytes⟩
  | .spent => ⟨0x7a6989#64, verifySpentBytes⟩
  | .undo => ⟨0x7a6a59#64, verifyUndoBytes⟩
  | .rest => ⟨0x7a6dd5#64, verifyRestBytes⟩
  | .attach => ⟨0x7a6e4a#64, verifyAttachBytes⟩
  | .append => ⟨0x7a6f18#64, verifyAppendBytes⟩
  | .check => ⟨0x7a6fb1#64, verifyCheckBytes⟩
  | .mark => ⟨0x7a7085#64, verifyMarkBytes⟩
  | .done => ⟨0x7a7186#64, verifyDoneBytes⟩
  | .fail => ⟨0x7a71b9#64, verifyFailBytes⟩
  | .above => ⟨0x7a71eb#64, verifyAboveBytes⟩

set_option maxRecDepth 65536 in
/-- The parts are loaded with the function. -/
theorem verify_parts {p : Permissions} {m : Memory} (code : Linked p BtcdBestAMD64.image m) :
    Linked p VerifyPart.image m := fun k => by
  have whole := code .bestVerify
  cases k
  · exact loaded_part whole 0 rfl rfl (by decide)
  · exact loaded_part whole 392 rfl rfl (by decide)
  · exact loaded_part whole 707 rfl rfl (by decide)
  · exact loaded_part whole 987 rfl rfl (by decide)
  · exact loaded_part whole 1076 rfl rfl (by decide)
  · exact loaded_part whole 1321 rfl rfl (by decide)
  · exact loaded_part whole 1481 rfl rfl (by decide)
  · exact loaded_part whole 1689 rfl rfl (by decide)
  · exact loaded_part whole 2581 rfl rfl (by decide)
  · exact loaded_part whole 2698 rfl rfl (by decide)
  · exact loaded_part whole 2904 rfl rfl (by decide)
  · exact loaded_part whole 3057 rfl rfl (by decide)
  · exact loaded_part whole 3269 rfl rfl (by decide)
  · exact loaded_part whole 3526 rfl rfl (by decide)
  · exact loaded_part whole 3577 rfl rfl (by decide)
  · exact loaded_part whole 3627 rfl rfl (by decide)

end BtcLean.Impl.ISA.X86.Chain
