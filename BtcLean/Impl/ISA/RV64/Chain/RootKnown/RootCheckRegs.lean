import BtcLean.Impl.ISA.RV64.Chain.RootFrame
import BtcLean.Impl.ISA.RV64.Chain.Texts

/-!
  # The type `RootCheckRegs`

  This type belongs to `RootKnown.lean`:
  CheckMerkleRoot in Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean BtcLean.Impl.BitcoinCore
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The registers after the prologue. -/
structure RootCheckRegs (cell : Word) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 160#64
  /-- The block. -/
  u8 : u 8 = r 10
  /-- The state. -/
  u9 : u 9 = r 11
  /-- The result false. -/
  u19 : u 19 = 0#64
  /-- The address of the guard. -/
  u20 : u 20 = cell
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4, 21, 22, 23, 24, 25, 26, 27] u r

end BtcLean.Impl.ISA.RV64.Chain
