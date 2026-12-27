import BtcLean.Impl.ISA.X86.Parse.RowsLoop

/-!
  # The registers of the input reader on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word)
open Wide

/-- The registers that the loop does not change. The vector has its header at
`h` and the current batch ends with the input `goal`. -/
structure InputRegs (r : Nat → Word) (h : Word) (n goal : Nat) (u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 136#64
  /-- The header. -/
  u13 : u 13 = h
  /-- The argument. -/
  u3 : u 3 = r 7
  /-- The end of the batch. -/
  u5 : u 5 = BitVec.ofNat 64 goal
  /-- One thirteenth modulo 2^64. -/
  u12 : u 12 = 5675921253449092805#64
  /-- The number of inputs. -/
  u15 : u 15 = BitVec.ofNat 64 n
  /-- The direction of the string instructions. -/
  df : Forward u

end BtcLean.Impl.ISA.X86.Parse
