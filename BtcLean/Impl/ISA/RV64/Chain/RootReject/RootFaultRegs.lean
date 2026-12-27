import BtcLean.Impl.ISA.RV64.Chain.Reject
import BtcLean.Impl.ISA.RV64.Chain.RootKnown

/-!
  # The type `RootFaultRegs`

  This type belongs to `RootReject.lean`:
  the rejections of `CheckMerkleRoot` in Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open Wide

/-- The registers of a rejection. -/
structure RootFaultRegs (cell : Word) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 160#64
  /-- The reason. -/
  u8 : u 8 = r 2 - 120#64
  /-- The state. -/
  u9 : u 9 = r 11
  /-- The message. -/
  u18 : u 18 = r 2 - 88#64
  /-- The result false. -/
  u19 : u 19 = 0#64
  /-- The address of the guard. -/
  u20 : u 20 = cell
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4, 21, 22, 23, 24, 25, 26, 27] u r

end BtcLean.Impl.ISA.RV64.Chain
