import BtcLean.Impl.ISA.BlockImages.CoreDataAMD64
import BtcLean.Impl.ISA.RV64.Chain.PowParamsAt
import BtcLean.Impl.ISA.RV64.Chain.StateInvalid
import BtcLean.Impl.ISA.X86.Chain.Literals
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
  # A call of `CheckBlockHeader` in Core on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (HeaderAt PowParamsAt FreshState)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- What the caller provides. RDI is the header, RSI the state and RDX the
parameters of the network. -/
structure Site (p : Permissions) (H : Heap (UserData p)) (params : PowParams) (x : BlockHeader)
    (r : Nat → Word) (m : Memory) : Prop where
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  forward : Forward r
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 4424#64, 4424)
  /-- The stack is in use. The return address belongs to it. -/
  stackTaken : H.Owned m (r 4 - 4424#64) 4432
  /-- The header. -/
  header : HeaderAt (user p) (r 7) x m
  /-- The parameters. -/
  params : PowParamsAt (user p) (r 2) params m
  /-- The state has no verdict yet. -/
  state : FreshState (user p) H (r 6) m
  /-- The state is not on the stack. -/
  stateGap : Apart (r 4 - 4424#64, 4432) (r 6, 72)
  /-- The texts of the rejection. -/
  texts : Literals p coreAMD64HeaderTextsBase coreAMD64HeaderTexts m

end BtcLean.Impl.ISA.X86.Chain.CheckHeader
