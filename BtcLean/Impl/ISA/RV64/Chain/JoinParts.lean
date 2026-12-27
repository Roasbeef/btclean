import BtcLean.Impl.ISA.BlockImages.BtcdBlockRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Part

/-!
  # The parts of maybeAcceptBlock in btcd on RV64

  The function has 600 bytes. Each part ends behind a call, a jump or a return, or where two
  paths meet. The parts leave out the error for a block without a parent, because the caller has
  looked for the parent before.

  Checked claims:
  * `join_parts`: the parts are loaded with the function.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.BlockImages
open Go Wide

/-- The bytes of the calls for the parent and of the call of checkBlockContext. -/
def joinStartBytes : Array (BitVec 8) := bytes! btcdRV64BlockAccept 0 128

/-- The bytes of the calls that save the block and look for its node. -/
def joinSaveBytes : Array (BitVec 8) := bytes! btcdRV64BlockAccept 128 258

/-- The bytes of the new node. -/
def joinNodeBytes : Array (BitVec 8) := bytes! btcdRV64BlockAccept 258 314

/-- The bytes of the calls for the best chain and for the notification. -/
def joinRestBytes : Array (BitVec 8) := bytes! btcdRV64BlockAccept 314 390

/-- The bytes of the returns after failed calls. -/
def joinReturnsBytes : Array (BitVec 8) := bytes! btcdRV64BlockAccept 390 438

/-- The bytes of the error for an invalid parent. -/
def joinParentErrorBytes : Array (BitVec 8) := bytes! btcdRV64BlockAccept 438 520

/-- The parts of maybeAcceptBlock. -/
inductive JoinPart where
  /-- It has the calls for the parent and the call of checkBlockContext. -/
  | start
  /-- It has the calls that save the block and look for its node. -/
  | save
  /-- It has the new node. -/
  | node
  /-- It has the calls for the best chain and for the notification. -/
  | rest
  /-- It has the returns after failed calls. -/
  | returns
  /-- It has the error for an invalid parent. -/
  | parentError

/-- The image of each part. -/
def JoinPart.image : JoinPart → CodeImage
  | .start => ⟨0x2d9b28#64, joinStartBytes⟩
  | .save => ⟨0x2d9ba8#64, joinSaveBytes⟩
  | .node => ⟨0x2d9c2a#64, joinNodeBytes⟩
  | .rest => ⟨0x2d9c62#64, joinRestBytes⟩
  | .returns => ⟨0x2d9cae#64, joinReturnsBytes⟩
  | .parentError => ⟨0x2d9cde#64, joinParentErrorBytes⟩

set_option maxRecDepth 65536 in
/-- The parts are loaded with the function. -/
theorem join_parts {p : Permissions} {m : Memory} (code : Linked p BtcdBlockRV64.image m) :
    Linked p JoinPart.image m := fun k => by
  have whole := code .blockAccept
  cases k
  · exact loaded_part whole 0 rfl rfl rfl (by decide)
  · exact loaded_part whole 128 rfl rfl rfl (by decide)
  · exact loaded_part whole 258 rfl rfl rfl (by decide)
  · exact loaded_part whole 314 rfl rfl rfl (by decide)
  · exact loaded_part whole 390 rfl rfl rfl (by decide)
  · exact loaded_part whole 438 rfl rfl rfl (by decide)

end BtcLean.Impl.ISA.RV64.Chain
