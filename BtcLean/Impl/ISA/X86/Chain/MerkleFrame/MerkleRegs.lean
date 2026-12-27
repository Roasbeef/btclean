import BtcLean.Impl.ISA.X86.Wide.Tactic

/-!
  # The type `MerkleRegs`

  This type belongs to `MerkleFrame.lean`:
  the state of Core's merkle computation on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open Wide

/-- The registers of the function between its first and its last instructions. `f` tells
whether two neighbours were equal so far. -/
structure MerkleRegs (v : Word) (f : Bool) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 104#64
  /-- The place of the flag. -/
  u5 : u 5 = r 2
  /-- The place of the result. -/
  u12 : u 12 = r 7
  /-- The vector. -/
  u14 : u 14 = v
  /-- The flag. -/
  u15 : u 15 = if f then 1#64 else 0#64
  /-- The direction flag is clear. -/
  df : Forward u

end BtcLean.Impl.ISA.X86.Chain
