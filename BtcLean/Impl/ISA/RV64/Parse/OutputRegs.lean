import BtcLean.Impl.ISA.RV64.Parse.RowsLoop

/-!
  # The registers of the output reader on RV64

  Checked claims: none. The module states the values in the loop.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The registers that the loop does not change. The vector has its header at
`h`, `n` outputs follow and the current batch ends with number `goal`. -/
structure OutputRegs (r : Nat → Word) (h : Word) (n goal : Nat) (u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 144#64
  /-- The argument. -/
  u8 : u 8 = r 10
  /-- The end of the batch. -/
  u9 : u 9 = BitVec.ofNat 64 goal
  /-- One fifth modulo 2^64. -/
  u18 : u 18 = 14757395258967641293#64
  /-- The amount of a new output. -/
  u19 : u 19 = 18446744073709551615#64
  /-- The largest position that allows eight more bytes. -/
  u20 : u 20 = 18446744073709551607#64
  /-- The number of outputs. -/
  u21 : u 21 = BitVec.ofNat 64 n
  /-- The largest number of outputs in a vector. -/
  u22 : u 22 = 230584300921369395#64
  /-- The header. -/
  u26 : u 26 = h
  /-- The registers for threads and global data. -/
  kept : Keeps [3, 4] u r

end BtcLean.Impl.ISA.RV64.Parse
