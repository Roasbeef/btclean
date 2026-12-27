import BtcLean.Consensus.BlockWitness
import BtcLean.Impl.ISA.RV64.Chain.CheckMerkleRoot
import BtcLean.Impl.ISA.RV64.Chain.PrintedTexts

/-!
  # The type `Regs`

  This type belongs to `Frame.lean`:
  the frame of CheckWitnessMalleation of Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CheckWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The registers that the function never touches. -/
abbrev untouched : List Nat := [3, 4, 23, 24, 25, 26, 27]

/-- The registers that the function keeps after its first instructions. -/
structure Regs (cell : Word) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 304#64
  /-- The state. -/
  u8 : u 8 = r 12
  /-- The block. -/
  u9 : u 9 = r 10
  /-- The address of the guard. -/
  u18 : u 18 = cell
  /-- Registers that the function never touches. -/
  kept : Keeps untouched u r

end BtcLean.Impl.ISA.RV64.Chain.CheckWitness
