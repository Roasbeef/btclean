import BtcLean.Impl.ISA.RV64.Chain.RowWords
import BtcLean.Impl.ISA.RV64.Chain.StringStore
import BtcLean.Impl.ISA.RV64.Chain.TextLength

/-!
  # The type `TextRegs`

  This type belongs to `StringOf.lean`:
  building a string from a text constant in Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

/-- The registers after the prologue. -/
structure TextRegs (cell : Word) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 64#64
  /-- The string. -/
  u9 : u 9 = r 10
  /-- The text. -/
  u19 : u 19 = r 11
  /-- The pointer to the guard. -/
  u20 : u 20 = cell
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4, 21, 22, 23, 24, 25, 26, 27] u r

end BtcLean.Impl.ISA.RV64.Chain
