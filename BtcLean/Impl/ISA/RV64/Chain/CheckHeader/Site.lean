import BtcLean.Impl.ISA.BlockImages.CoreHeaderRV64
import BtcLean.Impl.ISA.RV64.Chain.Constant
import BtcLean.Impl.ISA.RV64.Chain.PowParamsAt
import BtcLean.Impl.ISA.RV64.Chain.StateInvalid

/-!
  # A call of `CheckBlockHeader` in Core on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CheckHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- What the caller provides. A0 is the header, A1 the state and A2 the
parameters of the network. -/
structure Site (p : Permissions) (H : Heap (Data p)) (params : PowParams) (x : BlockHeader)
    (r : Nat → Word) (m : Memory) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (r 2 - 4720#64, 4720)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 2 - 4720#64) 4720
  /-- The header. -/
  header : HeaderAt p (r 10) x m
  /-- The parameters. -/
  params : PowParamsAt p (r 12) params m
  /-- The state has no verdict yet. -/
  state : FreshState p H (r 11) m
  /-- The state is not on the stack. -/
  stateGap : Apart (r 2 - 4720#64, 4720) (r 11, 72)
  /-- The texts of the rejection. -/
  texts : Constant p coreRV64HeaderTextsBase coreRV64HeaderTexts m

end BtcLean.Impl.ISA.RV64.Chain.CheckHeader
