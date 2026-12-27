import BtcLean.Impl.ISA.X86.Parse.ReaderSite

/-!
  # The registers of Core's block reader in the header on x86-64

  Checked claims: none. The module states what the parts of the header keep.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic
open RV64.Wide (Keeps)
open Wide

/-- The registers between two parts of the header. The stream is at `a`. -/
structure HeadRegs (r : Nat → Word) (a : Word) (u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 88#64
  /-- The stream. -/
  u3 : u 3 = a
  /-- The block. -/
  u5 : u 5 = r 6
  /-- The vector of transactions. -/
  u12 : u 12 = r 6 + 80#64
  /-- The direction flag is clear. -/
  df : Forward u
  /-- The registers that the function has not used. -/
  kept : Keeps [13, 14, 15] u r

end BtcLean.Impl.ISA.X86.Parse
