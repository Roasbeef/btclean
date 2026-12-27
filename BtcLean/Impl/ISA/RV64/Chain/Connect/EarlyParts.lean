import BtcLean.Impl.ISA.BlockImages.CoreConnectRV64
import BtcLean.Impl.ISA.RV64.Chain.CodePart

/-!
# The parts of `ConnectBlock` before its loop

Checked claims:

* If `ConnectBlock` is in executable memory, so is each of these parts.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.BlockImages
open Wide

set_option maxRecDepth 65536

/-- The hash of the block, the call of `CheckBlock`, and the return from the function. -/
def connectOpens : CodeImage :=
  ⟨coreRV64ConnectBlockBase, code_bytes% coreRV64ConnectBlock 0 408⟩

/-- The comparison with the best block, the test for the genesis block, and the option for
scripts. -/
def connectBests : CodeImage :=
  ⟨coreRV64ConnectBlockBase + 408#64, code_bytes% coreRV64ConnectBlock 408 454⟩

/-- The check for old outputs and the script flags. -/
def connectRepeats : CodeImage :=
  ⟨coreRV64ConnectBlockBase + 862#64, code_bytes% coreRV64ConnectBlock 862 454⟩

/-- The vectors and the numbers of the loop. -/
def connectFrames : CodeImage :=
  ⟨coreRV64ConnectBlockBase + 1316#64, code_bytes% coreRV64ConnectBlock 1316 494⟩

/-- The test for the height from which the check for old outputs is on again. -/
def connectLimits : CodeImage :=
  ⟨coreRV64ConnectBlockBase + 5146#64, code_bytes% coreRV64ConnectBlock 5146 24⟩

/-- The request for the block of the undo data. -/
def connectReserves : CodeImage :=
  ⟨coreRV64ConnectBlockBase + 4334#64, code_bytes% coreRV64ConnectBlock 4334 156⟩

/-- The null pointer instead of the queue of the workers. -/
def connectQueues : CodeImage :=
  ⟨coreRV64ConnectBlockBase + 6326#64, code_bytes% coreRV64ConnectBlock 6326 6⟩

/-- The end of the search for a nonzero byte in the hash of the assumed valid block. -/
def connectNulls : CodeImage :=
  ⟨coreRV64ConnectBlockBase + 6338#64, code_bytes% coreRV64ConnectBlock 6338 26⟩

variable {p : Permissions} {m : Memory}

/-- The first part is in executable memory. -/
theorem connectOpens_loaded (h : Loaded p (CoreConnectRV64.image .connectBlock) m) :
    Loaded p connectOpens m :=
  h.part 0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- So is the second part. -/
theorem connectBests_loaded (h : Loaded p (CoreConnectRV64.image .connectBlock) m) :
    Loaded p connectBests m :=
  h.part 408 (by decide) rfl (by decide +kernel) (by decide +kernel)

/-- So is the third part. -/
theorem connectRepeats_loaded (h : Loaded p (CoreConnectRV64.image .connectBlock) m) :
    Loaded p connectRepeats m :=
  h.part 862 (by decide) rfl (by decide +kernel) (by decide +kernel)

/-- So is the test for the height. -/
theorem connectLimits_loaded (h : Loaded p (CoreConnectRV64.image .connectBlock) m) :
    Loaded p connectLimits m :=
  h.part 5146 (by decide) rfl (by decide +kernel) (by decide +kernel)

/-- So is the request for the undo data. -/
theorem connectReserves_loaded (h : Loaded p (CoreConnectRV64.image .connectBlock) m) :
    Loaded p connectReserves m :=
  h.part 4334 (by decide) rfl (by decide +kernel) (by decide +kernel)

/-- So is the null pointer for the queue. -/
theorem connectQueues_loaded (h : Loaded p (CoreConnectRV64.image .connectBlock) m) :
    Loaded p connectQueues m :=
  h.part 6326 (by decide) rfl (by decide +kernel) (by decide +kernel)

/-- So is the end of the search. -/
theorem connectNulls_loaded (h : Loaded p (CoreConnectRV64.image .connectBlock) m) :
    Loaded p connectNulls m :=
  h.part 6338 (by decide) rfl (by decide +kernel) (by decide +kernel)

/-- So is the last part. -/
theorem connectFrames_loaded (h : Loaded p (CoreConnectRV64.image .connectBlock) m) :
    Loaded p connectFrames m :=
  h.part 1316 (by decide) rfl (by decide +kernel) (by decide +kernel)

end BtcLean.Impl.ISA.RV64.Chain
