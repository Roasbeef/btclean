import BtcLean.Impl.ISA.BlockImages.CoreConnectRV64
import BtcLean.Impl.ISA.RV64.Chain.CodePart

/-!
# The code of the rejections of `ConnectBlock`

Checked claims: the parts are parts of the image of the function.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.BlockImages
open Wide

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory}

/-- The rejection of a coinbase that pays too much. -/
def connectAmount : CodeImage :=
  ⟨coreRV64ConnectBlockBase + 3844#64, code_bytes% coreRV64ConnectBlock 3844 210⟩

/-- It is a part of the function. -/
theorem connectAmount_loaded (h : Loaded p (CoreConnectRV64.image .connectBlock) m) :
    Loaded p connectAmount m :=
  h.part 3844 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- The rejection of a block that would overwrite unspent outputs. -/
def connectOverwrite : CodeImage :=
  ⟨coreRV64ConnectBlockBase + 1032#64, code_bytes% coreRV64ConnectBlock 1032 160⟩

/-- It is loaded. -/
theorem connectOverwrite_loaded (h : Loaded p (CoreConnectRV64.image .connectBlock) m) :
    Loaded p connectOverwrite m :=
  h.part 1032 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- The rejection of a block that does not pass `CheckBlock`. -/
def connectBlocked : CodeImage :=
  ⟨coreRV64ConnectBlockBase + 224#64, code_bytes% coreRV64ConnectBlock 224 358⟩

/-- It is loaded. -/
theorem connectBlocked_loaded (h : Loaded p (CoreConnectRV64.image .connectBlock) m) :
    Loaded p connectBlocked m :=
  h.part 224 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- The rejection of a block with too many signature operations. -/
def connectCost : CodeImage :=
  ⟨coreRV64ConnectBlockBase + 6686#64, code_bytes% coreRV64ConnectBlock 6686 130⟩

/-- It is loaded. -/
theorem connectCost_loaded (h : Loaded p (CoreConnectRV64.image .connectBlock) m) :
    Loaded p connectCost m :=
  h.part 6686 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- The end of a rejection while the state of the transaction still exists. -/
def connectState : CodeImage :=
  ⟨coreRV64ConnectBlockBase + 7438#64, code_bytes% coreRV64ConnectBlock 7438 50⟩

/-- It is loaded. -/
theorem connectState_loaded (h : Loaded p (CoreConnectRV64.image .connectBlock) m) :
    Loaded p connectState m :=
  h.part 7438 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- The rejection of a block whose fees are out of range. -/
def connectFees : CodeImage :=
  ⟨coreRV64ConnectBlockBase + 7314#64, code_bytes% coreRV64ConnectBlock 7314 124⟩

/-- It is loaded. -/
theorem connectFees_loaded (h : Loaded p (CoreConnectRV64.image .connectBlock) m) :
    Loaded p connectFees m :=
  h.part 7314 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- The rejection of a block with a transaction that is not final for its relative locks. -/
def connectLocks : CodeImage :=
  ⟨coreRV64ConnectBlockBase + 7698#64, code_bytes% coreRV64ConnectBlock 7698 144⟩

/-- It is loaded. -/
theorem connectLocks_loaded (h : Loaded p (CoreConnectRV64.image .connectBlock) m) :
    Loaded p connectLocks m :=
  h.part 7698 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- The rejection of a transaction that `CheckTxInputs` has refused. -/
def connectInputs : CodeImage :=
  ⟨coreRV64ConnectBlockBase + 7488#64, code_bytes% coreRV64ConnectBlock 7488 210⟩

/-- It is loaded. -/
theorem connectInputs_loaded (h : Loaded p (CoreConnectRV64.image .connectBlock) m) :
    Loaded p connectInputs m :=
  h.part 7488 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- The rejection of a transaction with a script that fails. -/
def connectScripts : CodeImage :=
  ⟨coreRV64ConnectBlockBase + 7042#64, code_bytes% coreRV64ConnectBlock 7042 272⟩

/-- It is loaded. -/
theorem connectScripts_loaded (h : Loaded p (CoreConnectRV64.image .connectBlock) m) :
    Loaded p connectScripts m :=
  h.part 7042 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end BtcLean.Impl.ISA.RV64.Chain
