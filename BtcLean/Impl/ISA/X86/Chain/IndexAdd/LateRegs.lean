import BtcLean.Impl.ISA.X86.Wide.Call

/-!
  # The registers of `AddToBlockIndex` after the insertion on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open Wide

/-- The registers after the insertion of the node `z`. The registers were `r` at the start. -/
structure LateRegs (M z : Word) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 296#64
  /-- The new entry. -/
  u3 : u 3 = z + 40#64
  /-- The block manager. -/
  u12 : u 12 = M
  /-- The node. -/
  u13 : u 13 = z
  /-- The pointer to the best entry. -/
  u14 : u 14 = r 2
  /-- The direction flag is clear. -/
  forward : Forward u

end BtcLean.Impl.ISA.X86.Chain
