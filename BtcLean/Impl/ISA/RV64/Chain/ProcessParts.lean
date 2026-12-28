import BtcLean.Impl.ISA.BlockImages.BtcdBlockRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Part

/-!
  # The parts of ProcessBlock in btcd on RV64

  The function has 1572 bytes. Each part ends behind a call, a jump or a return, or where two
  paths meet. A part that ends with a short instruction has two more bytes, because the decoder
  reads four bytes. The parts leave out the rules for checkpoints and the returns after errors of
  the database.

  Checked claims:
  * `process_parts`: the parts are loaded with the function.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.BlockImages
open Go Wide

/-- The bytes of the lock and the call for the hash. -/
def processStartBytes : Array (BitVec 8) := bytes! btcdRV64BlockProcess 0 114

/-- The bytes of the first call of blockExists. -/
def processKnownBytes : Array (BitVec 8) := bytes! btcdRV64BlockProcess 114 282

/-- The bytes of the lookup of orphans and the call of checkBlockSanity. -/
def processCheckBytes : Array (BitVec 8) := bytes! btcdRV64BlockProcess 282 346

/-- The bytes of the call for the last checkpoint. -/
def processPointBytes : Array (BitVec 8) := bytes! btcdRV64BlockProcess 346 372

/-- The bytes of the second call of blockExists. -/
def processParentBytes : Array (BitVec 8) := bytes! btcdRV64BlockProcess 652 678

/-- The bytes of the calls of maybeAcceptBlock and processOrphans. -/
def processAcceptBytes : Array (BitVec 8) := bytes! btcdRV64BlockProcess 678 714

/-- The bytes of the last message of the logger. -/
def processDoneBytes : Array (BitVec 8) := bytes! btcdRV64BlockProcess 714 830

/-- The bytes of the calls for a block without a parent. -/
def processOrphanBytes : Array (BitVec 8) := bytes! btcdRV64BlockProcess 960 1100

/-- The bytes of an error of maybeAcceptBlock. -/
def processAcceptFailBytes : Array (BitVec 8) := bytes! btcdRV64BlockProcess 912 926

/-- The bytes of an error of checkBlockSanity. -/
def processSanityFailBytes : Array (BitVec 8) := bytes! btcdRV64BlockProcess 1230 1244

/-- The bytes of the error for a known orphan. -/
def processOrphanFailBytes : Array (BitVec 8) := bytes! btcdRV64BlockProcess 1278 1354

/-- The bytes of the error for a known block. -/
def processKnownFailBytes : Array (BitVec 8) := bytes! btcdRV64BlockProcess 1388 1464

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
  | .check => ⟨0x2edbd2#64, processCheckBytes⟩
  | .point => ⟨0x2edc12#64, processPointBytes⟩
  | .parent => ⟨0x2edd44#64, processParentBytes⟩
  | .accept => ⟨0x2edd5e#64, processAcceptBytes⟩
  | .done => ⟨0x2edd82#64, processDoneBytes⟩
  | .orphan => ⟨0x2ede78#64, processOrphanBytes⟩
  | .acceptFail => ⟨0x2ede48#64, processAcceptFailBytes⟩
  | .sanityFail => ⟨0x2edf86#64, processSanityFailBytes⟩
  | .orphanFail => ⟨0x2edfb6#64, processOrphanFailBytes⟩
  | .knownFail => ⟨0x2ee024#64, processKnownFailBytes⟩

set_option maxRecDepth 65536 in
/-- The parts are loaded with the function. -/
theorem process_parts {p : Permissions} {m : Memory} (code : Linked p BtcdBlockRV64.image m) :
    Linked p ProcessPart.image m := fun k => by
  have whole := code .blockProcess
  cases k
  · exact loaded_part whole 0 rfl rfl rfl (by decide)
  · exact loaded_part whole 114 rfl rfl rfl (by decide)
  · exact loaded_part whole 282 rfl rfl rfl (by decide)
  · exact loaded_part whole 346 rfl rfl rfl (by decide)
  · exact loaded_part whole 652 rfl rfl rfl (by decide)
  · exact loaded_part whole 678 rfl rfl rfl (by decide)
  · exact loaded_part whole 714 rfl rfl rfl (by decide)
  · exact loaded_part whole 960 rfl rfl rfl (by decide)
  · exact loaded_part whole 912 rfl rfl rfl (by decide)
  · exact loaded_part whole 1230 rfl rfl rfl (by decide)
  · exact loaded_part whole 1278 rfl rfl rfl (by decide)
  · exact loaded_part whole 1388 rfl rfl rfl (by decide)

end BtcLean.Impl.ISA.RV64.Chain
