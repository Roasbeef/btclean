import BtcLean.Impl.ISA.X86.WitnessProgramExit

/-!
  # The registers of the Taproot rules on x86-64

  Checked claims:
  * R13 has the status pointer and R14 the witness items.
-/

namespace BtcLean.Impl.ISA.X86.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE put put_apply)
open Witness

/-- The registers in the Taproot part of the function. -/
structure Site (C : ProgramCall) (fs src pc : Word) (u : State) : Prop where
  /-- The registers of the body. -/
  site : ProgramSite C fs pc u
  /-- The status pointer. -/
  status : u.regs 13 = C.err
  /-- The witness items. -/
  items : u.regs 14 = src
  /-- The low byte of R15 is the argument for P2SH, which is false. -/
  bare : (u.regs 15).truncate 8 = 0#8

end BtcLean.Impl.ISA.X86.CoreTaproot
