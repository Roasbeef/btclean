import BtcLean.Impl.ISA.X86.Slots

/-!
  # The parts of an insertion into a full stack on x86-64

  The binary has two copies of the code that moves a full stack to a larger
  block. One inserts at any place, and the other one is part of
  `vector::push_back`. They differ in addresses, registers and spilled
  words. A plan lists these differences for one run.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The addresses, registers and spilled words of an insertion. The register
maps get the address of the new outer block. -/
structure InsertPlan where
  /-- The return address of the request for the outer block. -/
  outerBack : Word
  /-- The return address of the request for the contents. -/
  itemBack : Word
  /-- The return address of memmove. -/
  copyBack : Word
  /-- The place after the copy of the contents. -/
  filled : Word
  /-- The return address of the release. -/
  freed : Word
  /-- The register with the length after the copy. -/
  sizeAt : Nat
  /-- The registers during the request for the outer block. -/
  outerRegs : Nat → Word
  /-- The registers during the request for the contents. -/
  itemRegs : Word → Nat → Word
  /-- The registers during memmove. -/
  copyRegs : Word → Nat → Word
  /-- The registers after the copy. -/
  filledRegs : Word → Nat → Word
  /-- The registers during the release. -/
  freedRegs : Word → Nat → Word
  /-- The spilled words during the request for the outer block. -/
  outerVals : List (Word × Word)
  /-- The spilled words during the request for the contents. -/
  itemVals : List (Word × Word)
  /-- The spilled words during memmove. -/
  copyVals : List (Word × Word)
  /-- The spilled words after the copy. -/
  filledVals : List (Word × Word)

end BtcLean.Impl.ISA.X86.Interpreter
