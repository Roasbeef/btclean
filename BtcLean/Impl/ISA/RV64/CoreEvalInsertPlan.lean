import BtcLean.Impl.ISA.X86.Slots

/-!
  # The parts of an insertion into a full stack on RV64

  The binary has two copies of the code that moves a full stack to a larger
  block. One inserts at any place, and the other one is part of
  `vector::push_back`. They differ in addresses and registers. A plan lists
  these differences for one run.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The addresses, registers and saved words of an insertion. The register
maps get the address of the new outer block and that of the contents. -/
structure InsertPlan where
  /-- The return address of the request for the outer block. -/
  outerBack : Word
  /-- The return address of the request for the contents. -/
  itemBack : Word
  /-- The place after the copy, which is the return address of memmove. -/
  filled : Word
  /-- The return address of the release. -/
  freed : Word
  /-- The registers during the request for the outer block. -/
  outerRegs : Nat → Word
  /-- The registers during the request for the contents. -/
  itemRegs : Word → Nat → Word
  /-- The registers during and after the copy. -/
  filledRegs : Word → Word → Nat → Word
  /-- The registers during the release. -/
  freedRegs : Word → Word → Nat → Word
  /-- The saved words of the frame. -/
  vals : List (Word × Word)

end BtcLean.Impl.ISA.RV64.CoreEval
