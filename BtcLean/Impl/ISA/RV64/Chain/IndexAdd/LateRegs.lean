import BtcLean.Impl.ISA.RV64.WideCall

/-!
  # The registers of `AddToBlockIndex` after the insertion on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open Wide

/-- The registers after the insertion of the node `z`. The registers were `r` at the start. -/
structure LateRegs (cell M z : Word) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 320#64
  /-- The block manager. -/
  u18 : u 18 = M
  /-- The pointer to the best entry. -/
  u19 : u 19 = r 12
  /-- The address of the guard. -/
  u20 : u 20 = cell
  /-- The new entry. -/
  u21 : u 21 = z + 40#64
  /-- The node. -/
  u22 : u 22 = z
  /-- The registers that the function does not use. -/
  kept : Keeps [3, 4, 26, 27] u r

end BtcLean.Impl.ISA.RV64.Chain
