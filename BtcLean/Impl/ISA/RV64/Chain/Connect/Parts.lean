import BtcLean.Impl.ISA.BlockImages.CoreConnectRV64
import BtcLean.Impl.ISA.RV64.Chain.CodePart

/-!
  # The parts of ConnectBlock

  `ConnectBlock` has 11178 bytes. The proofs of its loop run on five parts of
  at most 530 bytes.

  Checked claims:
  * If `ConnectBlock` is in executable memory, so is each of its parts.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.BlockImages
open Wide

set_option maxRecDepth 65536

/-- The first half of a round of the loop: the checks of the inputs. -/
def connectChecks : CodeImage :=
  ⟨coreRV64ConnectBlockBase + 1810#64, code_bytes% coreRV64ConnectBlock 1810 530⟩

/-- The second half of a round: the scripts and the coins. -/
def connectSpends : CodeImage :=
  ⟨coreRV64ConnectBlockBase + 2340#64, code_bytes% coreRV64ConnectBlock 2340 320⟩

/-- The two tests for a coinbase and the call that checks the scripts. -/
def connectScans : CodeImage :=
  ⟨coreRV64ConnectBlockBase + 4490#64, code_bytes% coreRV64ConnectBlock 4490 222⟩

/-- The release of the messages and the growth of the heights. -/
def connectDrops : CodeImage :=
  ⟨coreRV64ConnectBlockBase + 5038#64, code_bytes% coreRV64ConnectBlock 5038 172⟩

/-- The ends of the two tests for a coinbase after a byte that is not zero. -/
def connectFound : CodeImage :=
  ⟨coreRV64ConnectBlockBase + 5414#64, code_bytes% coreRV64ConnectBlock 5414 422⟩

variable {p : Permissions} {m : Memory}

/-- The first half of a round is in executable memory. -/
theorem connectChecks_loaded (h : Loaded p (CoreConnectRV64.image .connectBlock) m) :
    Loaded p connectChecks m :=
  h.part 1810 (by decide) rfl (by decide +kernel) (by decide +kernel)

/-- So is the second half. -/
theorem connectSpends_loaded (h : Loaded p (CoreConnectRV64.image .connectBlock) m) :
    Loaded p connectSpends m :=
  h.part 2340 (by decide) rfl (by decide +kernel) (by decide +kernel)

/-- So are the tests for a coinbase. -/
theorem connectScans_loaded (h : Loaded p (CoreConnectRV64.image .connectBlock) m) :
    Loaded p connectScans m :=
  h.part 4490 (by decide) rfl (by decide +kernel) (by decide +kernel)

/-- So is the release of the messages. -/
theorem connectDrops_loaded (h : Loaded p (CoreConnectRV64.image .connectBlock) m) :
    Loaded p connectDrops m :=
  h.part 5038 (by decide) rfl (by decide +kernel) (by decide +kernel)

/-- So are the ends of the tests. -/
theorem connectFound_loaded (h : Loaded p (CoreConnectRV64.image .connectBlock) m) :
    Loaded p connectFound m :=
  h.part 5414 (by decide) rfl (by decide +kernel) (by decide +kernel)

end BtcLean.Impl.ISA.RV64.Chain
