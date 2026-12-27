import BtcLean.Impl.ISA.RV64.Chain.StringAssign

/-!
  # The type `InvalidRegs`

  This type belongs to `StateInvalid.lean`:
  recording a rejection in Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

/-- The registers while the function copies the reason of `n` bytes. -/
structure InvalidRegs (cell : Word) (n : Nat) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 96#64
  /-- The state. -/
  u8 : u 8 = r 10
  /-- The reason. -/
  u9 : u 9 = r 12
  /-- The length of the reason. -/
  u19 : u 19 = BitVec.ofNat 64 n
  /-- The message. -/
  u20 : u 20 = r 13
  /-- The pointer to the guard. -/
  u21 : u 21 = cell
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4, 24, 25, 26, 27] u r

end BtcLean.Impl.ISA.RV64.Chain
