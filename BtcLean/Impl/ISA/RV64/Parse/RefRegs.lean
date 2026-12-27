import BtcLean.Impl.ISA.RV64.Parse.RefLayout
import BtcLean.Impl.ISA.RV64.Parse.RowsLoop
import BtcLean.Impl.ISA.RV64.Parse.WitnessAllowed

/-!
  # The registers of Core's reader of a block's transactions on RV64

  Checked claims: none. This module has definitions only.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word)
open Wide

/-- The registers that the loop does not change. The vector has its header at
`h`, the guard is at `cell`, `n` transactions follow and the current batch ends
with number `goal`. -/
structure RefRegs (r : Nat → Word) (h cell : Word) (n goal : Nat) (u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 128#64
  /-- The header. -/
  u9 : u 9 = h
  /-- The end of the batch. -/
  u19 : u 19 = BitVec.ofNat 64 goal
  /-- The argument. -/
  u20 : u 20 = r 10
  /-- The number of transactions. -/
  u21 : u 21 = BitVec.ofNat 64 n
  /-- The largest number of shared pointers in a vector. -/
  u22 : u 22 = 576460752303423487#64
  /-- The size of a batch. -/
  u23 : u 23 = 312500#64
  /-- The address of the guard. -/
  u24 : u 24 = cell
  /-- The registers for threads and global data. -/
  kept : Keeps [3, 4] u r

end BtcLean.Impl.ISA.RV64.Parse
