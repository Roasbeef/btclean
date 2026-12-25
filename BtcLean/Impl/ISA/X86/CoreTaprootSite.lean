import BtcLean.Impl.ISA.X86.WitnessProgramExit

/-!
  # The registers of the Taproot rules on x86-64

  Checked claims:
  * R13 has the status pointer, R14 the witness items and RBX the witness
    vector.
-/

namespace BtcLean.Impl.ISA.X86.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE put put_apply)
open Witness

/-- The registers in the Taproot part of the function. -/
structure Site (C : ProgramCall) (fs vec src pc : Word) (u : State) : Prop where
  /-- The registers of the body. -/
  site : ProgramSite C fs pc u
  /-- The status pointer. -/
  status : u.regs 13 = C.err
  /-- The witness items. -/
  items : u.regs 14 = src
  /-- The low byte of R15 is the argument for P2SH, which is false. -/
  bare : (u.regs 15).truncate 8 = 0#8
  /-- RBX has the witness vector. -/
  witness : u.regs 3 = vec

end BtcLean.Impl.ISA.X86.CoreTaproot
