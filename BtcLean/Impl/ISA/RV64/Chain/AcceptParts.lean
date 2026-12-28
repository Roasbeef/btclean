import BtcLean.Impl.ISA.BlockImages.BtcdAcceptRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Part

/-!
  # The parts of maybeAcceptBlockHeader in btcd on RV64

  The function has 2098 bytes. Each part ends behind a call, a jump or a
  return.

  Checked claims:
  * `accept_parts`: the parts are loaded with the function.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.BlockImages
open Go Wide

/-- The bytes of the calls for the parent. -/
def acceptStartBytes : Array (BitVec 8) := bytes! btcdRV64AcceptHeader 0 106

/-- The bytes of the hash of the header and the first copy of it. -/
def acceptHashBytes : Array (BitVec 8) := bytes! btcdRV64AcceptHeader 106 208

/-- The bytes of the second copy of the hash. -/
def acceptCopyBytes : Array (BitVec 8) := bytes! btcdRV64AcceptHeader 208 290

/-- The bytes of the calls for a node with this hash. -/
def acceptKnownBytes : Array (BitVec 8) := bytes! btcdRV64AcceptHeader 290 358

/-- The bytes of the calls of the header checks. -/
def acceptChecksBytes : Array (BitVec 8) := bytes! btcdRV64AcceptHeader 358 428

/-- The bytes of the new node and the next call. -/
def acceptNodeBytes : Array (BitVec 8) := bytes! btcdRV64AcceptHeader 428 490

/-- The bytes of the call for the database and the first comparison. -/
def acceptFlushBytes : Array (BitVec 8) := bytes! btcdRV64AcceptHeader 480 530

/-- The bytes of the new tip on top of the old one. -/
def acceptDirectBytes : Array (BitVec 8) := bytes! btcdRV64AcceptHeader 530 678

/-- The bytes of the comparison of the total work. -/
def acceptCompareBytes : Array (BitVec 8) := bytes! btcdRV64AcceptHeader 678 746

/-- The bytes of the log line for a side chain at the fork. -/
def acceptForkBytes : Array (BitVec 8) := bytes! btcdRV64AcceptHeader 746 1038

/-- The bytes of the log line for a longer side chain. -/
def acceptSideBytes : Array (BitVec 8) := bytes! btcdRV64AcceptHeader 1038 1342

/-- The bytes of the new tip on another chain. -/
def acceptSwitchBytes : Array (BitVec 8) := bytes! btcdRV64AcceptHeader 1342 1678

/-- The bytes of the returns after failed calls. -/
def acceptReturnsBytes : Array (BitVec 8) := bytes! btcdRV64AcceptHeader 1678 1742

/-- The bytes of the error for a descendant of an invalid block. -/
def acceptDescendErrorBytes : Array (BitVec 8) := bytes! btcdRV64AcceptHeader 1742 1840

/-- The bytes of the error for an invalid block. -/
def acceptBrokenErrorBytes : Array (BitVec 8) := bytes! btcdRV64AcceptHeader 1840 1936

/-- The bytes of the error for an invalid parent. -/
def acceptParentErrorBytes : Array (BitVec 8) := bytes! btcdRV64AcceptHeader 1936 2018

/-- The bytes of the error for an unknown parent. -/
def acceptOrphanErrorBytes : Array (BitVec 8) := bytes! btcdRV64AcceptHeader 2018 2098

/-- The parts of maybeAcceptBlockHeader. -/
inductive AcceptPart where
  /-- It has the calls for the parent. -/
  | start
  /-- It has the hash of the header and the first copy of it. -/
  | hash
  /-- It has the second copy of the hash. -/
  | copy
  /-- It has the calls for a node with this hash. -/
  | known
  /-- It has the calls of the header checks. -/
  | checks
  /-- It has the new node and the next call. -/
  | node
  /-- It has the call for the database and the first comparison. -/
  | flush
  /-- It has the new tip on top of the old one. -/
  | direct
  /-- It has the comparison of the total work. -/
  | compare
  /-- It has the log line for a side chain at the fork. -/
  | fork
  /-- It has the log line for a longer side chain. -/
  | side
  /-- It has the new tip on another chain. -/
  | switch
  /-- It has the returns after failed calls. -/
  | returns
  /-- It has the error for a descendant of an invalid block. -/
  | descendError
  /-- It has the error for an invalid block. -/
  | brokenError
  /-- It has the error for an invalid parent. -/
  | parentError
  /-- It has the error for an unknown parent. -/
  | orphanError
  /-- It is not a part of the function but the jump to `convTnoptr`. -/
  | flatJump

/-- The image of each part. -/
def AcceptPart.image : AcceptPart → CodeImage
  | .start => ⟨0x2dc2f0#64, acceptStartBytes⟩
  | .hash => ⟨0x2dc35a#64, acceptHashBytes⟩
  | .copy => ⟨0x2dc3c0#64, acceptCopyBytes⟩
  | .known => ⟨0x2dc412#64, acceptKnownBytes⟩
  | .checks => ⟨0x2dc456#64, acceptChecksBytes⟩
  | .node => ⟨0x2dc49c#64, acceptNodeBytes⟩
  | .flush => ⟨0x2dc4d0#64, acceptFlushBytes⟩
  | .direct => ⟨0x2dc502#64, acceptDirectBytes⟩
  | .compare => ⟨0x2dc596#64, acceptCompareBytes⟩
  | .fork => ⟨0x2dc5da#64, acceptForkBytes⟩
  | .side => ⟨0x2dc6fe#64, acceptSideBytes⟩
  | .switch => ⟨0x2dc82e#64, acceptSwitchBytes⟩
  | .returns => ⟨0x2dc97e#64, acceptReturnsBytes⟩
  | .descendError => ⟨0x2dc9be#64, acceptDescendErrorBytes⟩
  | .brokenError => ⟨0x2dfd10#64, acceptBrokenErrorBytes⟩
  | .parentError => ⟨0x2dca80#64, acceptParentErrorBytes⟩
  | .orphanError => ⟨0x2dcad2#64, acceptOrphanErrorBytes⟩
  | .flatJump => ⟨btcdRV64ConvTFlatJumpBase, btcdRV64ConvTFlatJump⟩

set_option maxRecDepth 65536 in
/-- The parts are loaded with the function. -/
theorem accept_parts {p : Permissions} {m : Memory} (code : Linked p BtcdAcceptRV64.image m) :
    Linked p AcceptPart.image m := fun k => by
  have whole := code .acceptHeader
  cases k
  · exact loaded_part whole 0 rfl rfl rfl (by decide)
  · exact loaded_part whole 106 rfl rfl rfl (by decide)
  · exact loaded_part whole 208 rfl rfl rfl (by decide)
  · exact loaded_part whole 290 rfl rfl rfl (by decide)
  · exact loaded_part whole 358 rfl rfl rfl (by decide)
  · exact loaded_part whole 428 rfl rfl rfl (by decide)
  · exact loaded_part whole 480 rfl rfl rfl (by decide)
  · exact loaded_part whole 530 rfl rfl rfl (by decide)
  · exact loaded_part whole 678 rfl rfl rfl (by decide)
  · exact loaded_part whole 746 rfl rfl rfl (by decide)
  · exact loaded_part whole 1038 rfl rfl rfl (by decide)
  · exact loaded_part whole 1342 rfl rfl rfl (by decide)
  · exact loaded_part whole 1678 rfl rfl rfl (by decide)
  · exact loaded_part whole 1742 rfl rfl rfl (by decide)
  · exact loaded_part whole 1840 rfl rfl rfl (by decide)
  · exact loaded_part whole 1936 rfl rfl rfl (by decide)
  · exact loaded_part whole 2018 rfl rfl rfl (by decide)
  · exact code .convTFlatJump

end BtcLean.Impl.ISA.RV64.Chain
