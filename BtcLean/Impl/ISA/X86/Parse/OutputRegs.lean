import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
  # The registers of the loop that reads outputs in Core on x86-64

  Checked claims: none. The module states the values.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The registers that the loop does not change. The vector has its header at
`h`, `n` outputs follow and the current batch ends with number `goal`. -/
structure OutputRegs (r : Nat → Word) (h : Word) (n goal : Nat) (u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 104#64
  /-- The argument. -/
  u5 : u 5 = r 7
  /-- The end of the batch. -/
  u3 : u 3 = BitVec.ofNat 64 goal
  /-- One fifth modulo 2^64. -/
  u12 : u 12 = 14757395258967641293#64
  /-- The number of outputs. -/
  u13 : u 13 = BitVec.ofNat 64 n
  /-- The header. -/
  u14 : u 14 = h
  /-- The direction flag is clear. -/
  df : Forward u

end BtcLean.Impl.ISA.X86.Parse
