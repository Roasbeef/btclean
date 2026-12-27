import BtcLean.Impl.ISA.RV64.Chain.RowWords
import BtcLean.Impl.ISA.RV64.Chain.StringStore

/-!
  # The type `AssignRegs`

  This type belongs to `StringAssign.lean`:
  assigning a string in Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

/-- The registers after the prologue. -/
structure AssignRegs (cell : Word) (n : Nat) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 80#64
  /-- The new string. -/
  u8 : u 8 = r 10
  /-- The source. -/
  u9 : u 9 = r 11
  /-- The length. -/
  u19 : u 19 = BitVec.ofNat 64 n
  /-- The pointer to the guard. -/
  u20 : u 20 = cell
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4, 23, 24, 25, 26, 27] u r

end BtcLean.Impl.ISA.RV64.Chain
