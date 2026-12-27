import BtcLean.Impl.ISA.X86.Parse.ReaderSite
import BtcLean.Impl.ISA.X86.Wide.Access

/-!
  # The registers of the loop over shared pointers on x86-64

  Checked claims: none. The module states what the loop keeps.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The registers that the loop does not change. The vector has its header at
`h`, `n` transactions follow and the current batch ends with number `goal`. -/
structure RefRegs (r : Nat → Word) (h : Word) (n goal : Nat) (u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 88#64
  /-- The stream argument. -/
  u12 : u 12 = r 7
  /-- The header. -/
  u14 : u 14 = h
  /-- The end of the batch. -/
  u5 : u 5 = BitVec.ofNat 64 goal
  /-- The number of transactions. -/
  u13 : u 13 = BitVec.ofNat 64 n
  /-- The direction flag is clear. -/
  df : Forward u

end BtcLean.Impl.ISA.X86.Parse
