import BtcLean.Impl.ISA.X86.Wide.Tactic

/-!
  # The registers of Core's script reader on x86-64

  These registers have the same values from the prologue to the return.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open Wide

/-- The registers after the prologue. -/
structure ReadRegs (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 88#64
  /-- The cursor. -/
  u5 : u 5 = r 7
  /-- The place of the opcode. -/
  u12 : u 12 = r 2
  /-- The vector. -/
  u3 : u 3 = r 1
  /-- The direction flag. -/
  df : Forward u

end BtcLean.Impl.ISA.X86.Chain
