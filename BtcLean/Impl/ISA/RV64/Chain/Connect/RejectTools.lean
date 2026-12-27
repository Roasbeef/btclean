import BtcLean.Impl.ISA.RV64.Chain.MessageLibrary
import BtcLean.Impl.ISA.BlockImages.CoreIndexRV64
import BtcLean.Impl.ISA.BlockImages.CoreRejectRV64
import BtcLean.Impl.ISA.RV64.Chain.Connect.RejectLibrary

/-!
# What the rejections of `ConnectBlock` need

The rejections print into the log and copy texts from the read-only data into the state.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The printing functions and the texts. -/
structure RejectTools (p : Permissions) (lib : Library) (H : Heap (Data p)) (m : Memory) :
    Prop where
  /-- The functions of the log, `ToString`, `_` and `FatalError`. -/
  log : lib.Covers (rejectLibrary H)
  /-- The printing functions of `uint256` and `tinyformat`. -/
  maker : lib.Covers (makerLibrary H)
  /-- The texts of the rejections of `ConnectBlock`. -/
  texts : Constant p coreRV64RejectTextsBase coreRV64RejectTexts m
  /-- The empty text. -/
  empty : Constant p coreRV64EmptyTextBase coreRV64EmptyText m
  /-- The destructor of the vector of script checks. -/
  checksDrop : Loaded p (CoreRejectRV64.image .checksDrop) m

end BtcLean.Impl.ISA.RV64.Chain
