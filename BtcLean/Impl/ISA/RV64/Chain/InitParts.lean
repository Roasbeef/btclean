import BtcLean.Impl.ISA.BlockImages.BtcdHeaderRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Part

/-!
  # The parts of initBlockNode in btcd on RV64

  The function builds the node on its stack, moves it to its place and then
  sets the links. The parts cover the code up to the links. Each part ends
  behind a call or a branch.

  Checked claims:
  * `init_parts`: the parts are loaded with the function.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.BlockImages
open Go Wide

/-- The bytes of the frame and the hash of the header. -/
def initStartBytes : Array (BitVec 8) := bytes! btcdRV64InitNode 0 64

/-- The bytes of the copies of the hash and the work. -/
def initHashesBytes : Array (BitVec 8) := bytes! btcdRV64InitNode 64 238

/-- The bytes of the time and the hash of the new node. -/
def initTimeBytes : Array (BitVec 8) := bytes! btcdRV64InitNode 238 428

/-- The bytes of the fields of the new node. -/
def initFieldsBytes : Array (BitVec 8) := bytes! btcdRV64InitNode 428 552

/-- The bytes of the write barrier. -/
def initBarrierBytes : Array (BitVec 8) := bytes! btcdRV64InitNode 552 586

/-- The bytes of the move to the final place. -/
def initMovesBytes : Array (BitVec 8) := bytes! btcdRV64InitNode 586 716

/-- The parts of initBlockNode up to the links. -/
inductive InitPart where
  /-- It has the frame and the hash of the header. -/
  | start
  /-- It has the copies of the hash and the work. -/
  | hashes
  /-- It has the time and the hash of the new node. -/
  | time
  /-- It has the fields of the new node. -/
  | fields
  /-- It has the write barrier. -/
  | barrier
  /-- It has the move to the final place. -/
  | moves

/-- The image of each part. -/
def InitPart.image : InitPart → CodeImage
  | .start => ⟨0x2dcb78#64, initStartBytes⟩
  | .hashes => ⟨0x2dcbb8#64, initHashesBytes⟩
  | .time => ⟨0x2dcc66#64, initTimeBytes⟩
  | .fields => ⟨0x2dcd24#64, initFieldsBytes⟩
  | .barrier => ⟨0x2dcda0#64, initBarrierBytes⟩
  | .moves => ⟨0x2dcdc2#64, initMovesBytes⟩

set_option maxRecDepth 65536 in
/-- The parts are loaded with the function. -/
theorem init_parts {p : Permissions} {m : Memory} (code : Linked p BtcdHeaderRV64.image m) :
    Linked p InitPart.image m := fun k => by
  have whole := code .initNode
  cases k
  · exact loaded_part whole 0 rfl rfl rfl (by decide)
  · exact loaded_part whole 64 rfl rfl rfl (by decide)
  · exact loaded_part whole 238 rfl rfl rfl (by decide)
  · exact loaded_part whole 428 rfl rfl rfl (by decide)
  · exact loaded_part whole 552 rfl rfl rfl (by decide)
  · exact loaded_part whole 586 rfl rfl rfl (by decide)

end BtcLean.Impl.ISA.RV64.Chain
