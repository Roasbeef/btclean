import BtcLean.Impl.ISA.BlockImages.BtcdBlockRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Part

/-!
  # The returns of ProcessBlock in btcd on RV64

  Each path of the function ends with its own copy of the same instructions. They call the
  deferred function, which frees the lock, and return.

  Checked claims:
  * `process_exits`: these copies are loaded with the function.

  Unfinished: the offsets are those of the previous btcd pin, and `ProcessBlock` has changed.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.BlockImages
open Go Wide

/-- The bytes of a return. -/
def processExitBytes : Array (BitVec 8) := bytes! btcdRV64BlockProcess 644 678

/-- The paths of ProcessBlock. -/
inductive ProcessExit where
  /-- The block has joined the index. -/
  | done
  /-- An orphan is not valid. -/
  | orphans
  /-- The function maybeAcceptBlock has refused the block. -/
  | accept
  /-- The block is a new orphan. -/
  | orphan
  /-- The function checkBlockSanity has refused the block. -/
  | sanity
  /-- The block is a known orphan. -/
  | orphanKnown
  /-- The database has the block. -/
  | known

/-- The address of each return. -/
def ProcessExit.start : ProcessExit → Word
  | .done => 0x2edd3c#64
  | .orphans => 0x2edd6a#64
  | .accept => 0x2f7578#64
  | .orphan => 0x2ede44#64
  | .sanity => 0x2ee006#64
  | .orphanKnown => 0x2ee072#64
  | .known => 0x2ee0de#64

/-- The image of each return. -/
def ProcessExit.image : ProcessExit → CodeImage
  | .done => ⟨0x2edd3c#64, processExitBytes⟩
  | .orphans => ⟨0x2edd6a#64, processExitBytes⟩
  | .accept => ⟨0x2f7578#64, processExitBytes⟩
  | .orphan => ⟨0x2ede44#64, processExitBytes⟩
  | .sanity => ⟨0x2ee006#64, processExitBytes⟩
  | .orphanKnown => ⟨0x2ee072#64, processExitBytes⟩
  | .known => ⟨0x2ee0de#64, processExitBytes⟩

set_option maxRecDepth 65536 in
/-- The returns are loaded with the function. -/
theorem process_exits {p : Permissions} {m : Memory} (code : Linked p BtcdBlockRV64.image m) :
    Linked p ProcessExit.image m := fun k => by
  have whole := code .blockProcess
  cases k
  · exact loaded_part whole 644 rfl rfl rfl (by decide)
  · exact loaded_part whole 690 rfl rfl rfl (by decide)
  · exact loaded_part whole 736 rfl rfl rfl (by decide)
  · exact loaded_part whole 908 rfl rfl rfl (by decide)
  · exact loaded_part whole 1358 rfl rfl rfl (by decide)
  · exact loaded_part whole 1466 rfl rfl rfl (by decide)
  · exact loaded_part whole 1574 rfl rfl rfl (by decide)

end BtcLean.Impl.ISA.RV64.Chain
