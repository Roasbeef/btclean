import BtcLean.Impl.ISA.BlockImages.CoreActiveRV64
import BtcLean.Impl.ISA.RV64.Chain.Coins.AlignedLibrary
import BtcLean.Impl.ISA.RV64.Chain.Objects.Given
import BtcLean.Impl.ISA.RV64.Chain.Tip.TipPlace
import BtcLean.Impl.ISA.RV64.Chain.Tips.ChainCode
import BtcLean.Impl.ISA.RV64.Chain.Tips.TipCover

/-!
  # The program around Core's `ConnectTip` and `DisconnectTip` on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The code, the constants and the allocator that a function which changes the tip needs. The code
is in the memory `m0`. -/
structure TipHost (p : Permissions) (lib : Library) (H : Heap (Data p)) (T : TipPlace)
    (cell : Word) (m0 : Memory) : Prop where
  /-- The host. -/
  host : Host p lib cell m0
  /-- The code of the chain selection. -/
  code : ChainCode p m0
  /-- The code of the functions that change the active chain. -/
  act : Linked p CoreActiveRV64.image m0
  /-- The allocator. -/
  cover : TipCover p lib H
  /-- The allocator for aligned blocks. -/
  aligned : lib.Covers (alignedLibrary H)
  /-- The program has more than one thread. -/
  threads : Given p 8 (13659328#64, 8) ∧ readLE m0 13659328#64 8 ≠ 0#64
  /-- The address of the table of the functions of a coin view. -/
  table : Given p 8 (13661360#64, 8) ∧ readLE m0 13661360#64 8 = 13519536#64
  /-- The queue of events. -/
  signals : T.signals ≠ 0#64

end BtcLean.Impl.ISA.RV64.Chain
