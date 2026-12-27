import BtcLean.Impl.ISA.BlockImages.CoreConnectRV64
import BtcLean.Impl.ISA.RV64.Chain.CodePart

/-!
# The parts of `ConnectBlock` after its loop

Checked claims:

* If `ConnectBlock` is in executable memory, so is each of these parts.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.BlockImages
open Wide

set_option maxRecDepth 65536

/-- The time that the loop took. -/
def connectTotals : CodeImage :=
  ⟨coreRV64ConnectBlockBase + 2656#64, code_bytes% coreRV64ConnectBlock 2656 44⟩

/-- The subsidy and the comparison with the outputs of the coinbase. -/
def connectRewards : CodeImage :=
  ⟨coreRV64ConnectBlockBase + 3754#64, code_bytes% coreRV64ConnectBlock 3754 90⟩

/-- The return of the blocks. -/
def connectFrees : CodeImage :=
  ⟨coreRV64ConnectBlockBase + 4052#64, code_bytes% coreRV64ConnectBlock 4052 282⟩

/-- The check of the guard and the return. -/
def connectReturns : CodeImage :=
  ⟨coreRV64ConnectBlockBase + 312#64, code_bytes% coreRV64ConnectBlock 312 96⟩

/-- The end of the queue. -/
def connectWaits : CodeImage :=
  ⟨coreRV64ConnectBlockBase + 6816#64, code_bytes% coreRV64ConnectBlock 6816 58⟩

/-- The time for the scripts. -/
def connectVerifies : CodeImage :=
  ⟨coreRV64ConnectBlockBase + 7876#64, code_bytes% coreRV64ConnectBlock 7876 44⟩

/-- The undo data, the status of the entry, and the new best block. -/
def connectWrites : CodeImage :=
  ⟨coreRV64ConnectBlockBase + 8802#64, code_bytes% coreRV64ConnectBlock 8802 286⟩

variable {p : Permissions} {m : Memory}

/-- It is loaded. -/
theorem connectTotals_loaded (h : Loaded p (CoreConnectRV64.image .connectBlock) m) :
    Loaded p connectTotals m :=
  h.part 2656 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- It is loaded. -/
theorem connectRewards_loaded (h : Loaded p (CoreConnectRV64.image .connectBlock) m) :
    Loaded p connectRewards m :=
  h.part 3754 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- It is loaded. -/
theorem connectFrees_loaded (h : Loaded p (CoreConnectRV64.image .connectBlock) m) :
    Loaded p connectFrees m :=
  h.part 4052 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- It is loaded. -/
theorem connectReturns_loaded (h : Loaded p (CoreConnectRV64.image .connectBlock) m) :
    Loaded p connectReturns m :=
  h.part 312 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- It is loaded. -/
theorem connectWaits_loaded (h : Loaded p (CoreConnectRV64.image .connectBlock) m) :
    Loaded p connectWaits m :=
  h.part 6816 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- It is loaded. -/
theorem connectVerifies_loaded (h : Loaded p (CoreConnectRV64.image .connectBlock) m) :
    Loaded p connectVerifies m :=
  h.part 7876 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- It is loaded. -/
theorem connectWrites_loaded (h : Loaded p (CoreConnectRV64.image .connectBlock) m) :
    Loaded p connectWrites m :=
  h.part 8802 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end BtcLean.Impl.ISA.RV64.Chain
