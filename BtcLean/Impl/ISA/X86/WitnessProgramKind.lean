import BtcLean.Impl.ISA.X86.WitnessProgramExit

/-!
  # The registers for the rules of version 0 on x86-64

  VerifyWitnessProgram selects a rule by the size of the program.

  Checked claims:
  * This module states a condition. It has no theorem.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The registers after the size test. R13 has the status pointer and R14
the witness items. -/
structure ProgramKind (C : ProgramCall) (src : Word) (n : Nat) (v : State) : Prop where
  /-- The size of all headers. -/
  bytes : v.regs 0 = word (24 * n)
  /-- The status pointer, still in its argument register. -/
  arg : v.regs 9 = C.err
  /-- The number of items. -/
  count : v.regs 12 = word n
  /-- The status pointer. -/
  status : v.regs 13 = C.err
  /-- The items. -/
  items : v.regs 14 = src
  /-- XMM0 is clear. -/
  low : v.regs 16 = 0
  /-- So is its upper half. -/
  high : v.regs 17 = 0

end BtcLean.Impl.ISA.X86.Witness
