import BtcLean.Impl.ISA.RV64.Chain.CheckWitness.Regs

/-!
  # The registers of ContextualCheckBlock in Core on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word)
open Wide

/-- The registers that the function never touches. -/
abbrev untouched : List Nat := [3, 4]

/-- The registers that the function keeps after its first instructions. Register 8
holds `n`, which is the height of the block until the end of the check for it. -/
structure Regs (cell n : Word) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 800#64
  /-- The height at first. -/
  u8 : u 8 = n
  /-- The state. -/
  u9 : u 9 = r 11
  /-- The block. -/
  u18 : u 18 = r 10
  /-- The entry of the previous block. -/
  u19 : u 19 = r 13
  /-- The manager. -/
  u20 : u 20 = r 12
  /-- The address of the guard. -/
  u21 : u 21 = cell
  /-- Registers that the function never touches. -/
  kept : Keeps untouched u r

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
