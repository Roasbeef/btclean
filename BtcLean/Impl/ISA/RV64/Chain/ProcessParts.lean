import BtcLean.Impl.ISA.BlockImages.BtcdBlockRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Part

/-!
  # The parts of ProcessBlock in btcd on RV64

  The function has 1676 bytes. Each part ends behind a call, a jump or a return, or where two
  paths meet. A part that ends with a short instruction has two more bytes, because the decoder
  reads four bytes. The parts leave out the rules for checkpoints and the returns after errors of
  the database.

  Checked claims:
  * `process_parts`: the parts are loaded with the function.

  Unfinished: the offsets are those of the previous btcd pin, and `ProcessBlock` has changed.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.BlockImages
open Go Wide

/-- The bytes of the lock and the call for the hash. -/
def processStartBytes : Array (BitVec 8) := bytes! btcdRV64BlockProcess 0 114

/-- The bytes of the first call of blockExists. -/
def processKnownBytes : Array (BitVec 8) := bytes! btcdRV64BlockProcess 114 234

/-- The bytes of the lookup of orphans and the call of checkBlockSanity. -/
def processCheckBytes : Array (BitVec 8) := bytes! btcdRV64BlockProcess 234 298

/-- The bytes of the call for the last checkpoint. -/
def processPointBytes : Array (BitVec 8) := bytes! btcdRV64BlockProcess 298 324

/-- The bytes of the second call of blockExists. -/
def processParentBytes : Array (BitVec 8) := bytes! btcdRV64BlockProcess 468 494

/-- The bytes of the calls of maybeAcceptBlock and processOrphans. -/
def processAcceptBytes : Array (BitVec 8) := bytes! btcdRV64BlockProcess 494 530

/-- The bytes of the last message of the logger. -/
def processDoneBytes : Array (BitVec 8) := bytes! btcdRV64BlockProcess 530 646

/-- The bytes of the calls for a block without a parent. -/
def processOrphanBytes : Array (BitVec 8) := bytes! btcdRV64BlockProcess 770 910

/-- The bytes of an error of maybeAcceptBlock. -/
def processAcceptFailBytes : Array (BitVec 8) := bytes! btcdRV64BlockProcess 724 738

/-- The bytes of an error of checkBlockSanity. -/
def processSanityFailBytes : Array (BitVec 8) := bytes! btcdRV64BlockProcess 1346 1360

/-- The bytes of the error for a known orphan. -/
def processOrphanFailBytes : Array (BitVec 8) := bytes! btcdRV64BlockProcess 1392 1468

/-- The bytes of the error for a known block. -/
def processKnownFailBytes : Array (BitVec 8) := bytes! btcdRV64BlockProcess 1500 1576

/-- The parts of ProcessBlock. -/
inductive ProcessPart where
  /-- It has the lock and the call for the hash. -/
  | start
  /-- It has the first call of blockExists. -/
  | known
  /-- It has the lookup of orphans and the call of checkBlockSanity. -/
  | check
  /-- It has the call for the last checkpoint. -/
  | point
  /-- It has the second call of blockExists. -/
  | parent
  /-- It has the calls of maybeAcceptBlock and processOrphans. -/
  | accept
  /-- It has the last message of the logger. -/
  | done
  /-- It has the calls for a block without a parent. -/
  | orphan
  /-- It has an error of maybeAcceptBlock. -/
  | acceptFail
  /-- It has an error of checkBlockSanity. -/
  | sanityFail
  /-- It has the error for a known orphan. -/
  | orphanFail
  /-- It has the error for a known block. -/
  | knownFail

/-- The image of each part. -/
def ProcessPart.image : ProcessPart → CodeImage
  | .start => ⟨0x2edab8#64, processStartBytes⟩
  | .known => ⟨0x2edb2a#64, processKnownBytes⟩
  | .check => ⟨0x2edba2#64, processCheckBytes⟩
  | .point => ⟨0x2edbe2#64, processPointBytes⟩
  | .parent => ⟨0x2edc8c#64, processParentBytes⟩
  | .accept => ⟨0x2edca6#64, processAcceptBytes⟩
  | .done => ⟨0x2edcca#64, processDoneBytes⟩
  | .orphan => ⟨0x2eddba#64, processOrphanBytes⟩
  | .acceptFail => ⟨0x2edd8c#64, processAcceptFailBytes⟩
  | .sanityFail => ⟨0x2edffa#64, processSanityFailBytes⟩
  | .orphanFail => ⟨0x2ea548#64, processOrphanFailBytes⟩
  | .knownFail => ⟨0x2ee094#64, processKnownFailBytes⟩

set_option maxRecDepth 65536 in
/-- The parts are loaded with the function. -/
theorem process_parts {p : Permissions} {m : Memory} (code : Linked p BtcdBlockRV64.image m) :
    Linked p ProcessPart.image m := fun k => by
  have whole := code .blockProcess
  cases k
  · exact loaded_part whole 0 rfl rfl rfl (by decide)
  · exact loaded_part whole 114 rfl rfl rfl (by decide)
  · exact loaded_part whole 234 rfl rfl rfl (by decide)
  · exact loaded_part whole 298 rfl rfl rfl (by decide)
  · exact loaded_part whole 468 rfl rfl rfl (by decide)
  · exact loaded_part whole 494 rfl rfl rfl (by decide)
  · exact loaded_part whole 530 rfl rfl rfl (by decide)
  · exact loaded_part whole 770 rfl rfl rfl (by decide)
  · exact loaded_part whole 724 rfl rfl rfl (by decide)
  · exact loaded_part whole 1346 rfl rfl rfl (by decide)
  · exact loaded_part whole 1392 rfl rfl rfl (by decide)
  · exact loaded_part whole 1500 rfl rfl rfl (by decide)

end BtcLean.Impl.ISA.RV64.Chain
