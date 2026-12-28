import BtcLean.Impl.ISA.BlockImages.BtcdAcceptRV64
import BtcLean.Impl.ISA.BlockImages.BtcdBestRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Part

/-!
  # The parts of connectBestChain in btcd on RV64

  The function has 1888 bytes. Each part ends behind a call, a jump or a return. The
  parts leave out the log lines about an error of the database and the log line about a
  block below a checkpoint.

  Checked claims:
  * `connect_parts`: the parts are loaded with the function.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.BlockImages
open Go Wide

/-- The bytes of the entry and of the call that reads the status of the block. -/
def connectStartBytes : Array (BitVec 8) := bytes! btcdRV64BestConnect 0 146

/-- The bytes of the new view and of the call of checkConnectBlock. -/
def connectCheckBytes : Array (BitVec 8) := bytes! btcdRV64BestConnect 146 298

/-- The bytes of the calls that set the status of the block and save the index. -/
def connectMarkBytes : Array (BitVec 8) := bytes! btcdRV64BestConnect 298 378

/-- The bytes of the calls that connect the block. -/
def connectCoinsBytes : Array (BitVec 8) := bytes! btcdRV64BestConnect 484 560

/-- The bytes of the last calls for a connected block. -/
def connectDoneBytes : Array (BitVec 8) := bytes! btcdRV64BestConnect 726 796

/-- The bytes of the returns and of the test of the flag. -/
def connectReturnsBytes : Array (BitVec 8) := bytes! btcdRV64BestConnect 902 952

/-- The bytes of the comparison of the total work. -/
def connectCompareBytes : Array (BitVec 8) := bytes! btcdRV64BestConnect 1060 1128

/-- The bytes of the log line for a side chain at the fork. -/
def connectForkBytes : Array (BitVec 8) := bytes! btcdRV64BestConnect 1128 1364

/-- The bytes of the log line for a longer side chain. -/
def connectSideBytes : Array (BitVec 8) := bytes! btcdRV64BestConnect 1364 1610

/-- The bytes of the calls for another best chain. -/
def connectSwitchBytes : Array (BitVec 8) := bytes! btcdRV64BestConnect 1610 1766

/-- The bytes of the last return. -/
def connectEndBytes : Array (BitVec 8) := bytes! btcdRV64BestConnect 1872 1888

/-- The parts of connectBestChain. -/
inductive ConnectPart where
  /-- It has the entry and the call that reads the status of the block. -/
  | start
  /-- It has the new view and the call of checkConnectBlock. -/
  | check
  /-- It has the calls that set the status of the block and save the index. -/
  | mark
  /-- It has the calls that connect the block. -/
  | coins
  /-- It has the last calls for a connected block. -/
  | done
  /-- It has the returns and the test of the flag. -/
  | returns
  /-- It has the comparison of the total work. -/
  | compare
  /-- It has the log line for a side chain at the fork. -/
  | fork
  /-- It has the log line for a longer side chain. -/
  | side
  /-- It has the calls for another best chain. -/
  | switch
  /-- It has the last return. -/
  | end_
  /-- It is not a part of the function but the jump to `convTnoptr`. -/
  | flatJump

/-- The image of each part. -/
def ConnectPart.image : ConnectPart → CodeImage
  | .start => ⟨0x2e0f80#64, connectStartBytes⟩
  | .check => ⟨0x2e1012#64, connectCheckBytes⟩
  | .mark => ⟨0x2e10aa#64, connectMarkBytes⟩
  | .coins => ⟨0x2e1164#64, connectCoinsBytes⟩
  | .done => ⟨0x2e1256#64, connectDoneBytes⟩
  | .returns => ⟨0x2e1306#64, connectReturnsBytes⟩
  | .compare => ⟨0x2e13a4#64, connectCompareBytes⟩
  | .fork => ⟨0x2e13e8#64, connectForkBytes⟩
  | .side => ⟨0x2e14d4#64, connectSideBytes⟩
  | .switch => ⟨0x2e15ca#64, connectSwitchBytes⟩
  | .end_ => ⟨0x2e16d0#64, connectEndBytes⟩
  | .flatJump => ⟨btcdRV64ConvTFlatJumpBase, btcdRV64ConvTFlatJump⟩

set_option maxRecDepth 65536 in
/-- The parts are loaded with the function. -/
theorem connect_parts {p : Permissions} {m : Memory} (code : Linked p BtcdBestRV64.image m)
    (accept : Linked p BtcdAcceptRV64.image m) : Linked p ConnectPart.image m := fun k => by
  have whole := code .bestConnect
  cases k
  · exact loaded_part whole 0 rfl rfl rfl (by decide)
  · exact loaded_part whole 146 rfl rfl rfl (by decide)
  · exact loaded_part whole 298 rfl rfl rfl (by decide)
  · exact loaded_part whole 484 rfl rfl rfl (by decide)
  · exact loaded_part whole 726 rfl rfl rfl (by decide)
  · exact loaded_part whole 902 rfl rfl rfl (by decide)
  · exact loaded_part whole 1060 rfl rfl rfl (by decide)
  · exact loaded_part whole 1128 rfl rfl rfl (by decide)
  · exact loaded_part whole 1364 rfl rfl rfl (by decide)
  · exact loaded_part whole 1610 rfl rfl rfl (by decide)
  · exact loaded_part whole 1872 rfl rfl rfl (by decide)
  · exact accept .convTFlatJump

end BtcLean.Impl.ISA.RV64.Chain
