import BtcLean.Impl.ISA.CoreTaprootImages
import BtcLean.Impl.ISA.X86.WitnessProgramExit

/-!
  # The entry of the Schnorr check inside x86-64 VerifyWitnessProgram

  Checked claims:
  * The registers and the stack at the entry are stated relative to the frame
    of VerifyWitnessProgram.
-/

namespace BtcLean.Impl.ISA.X86.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open Witness

/-- The stack pointer in the body of CheckSchnorrSignature. -/
def checkSp (C : ProgramCall) : Word := C.sp + 18446744073709551440#64

/-- The slots that the check may change: the stack below the frame and the
cache of the output hash. -/
def checkSlots : List (Word × Nat) :=
  [(18446744073709502168#64, 49424), (616#64, 32), (648#64, 1)]

/-- The registers and the stack at the entry of the check. -/
structure Asked (C : ProgramCall) (fs sig len back : Word) (u : State) : Prop where
  /-- The program counter. -/
  pc : u.pc = coreAMD64CheckSchnorrSignatureBase
  /-- The thread base. -/
  tls : u.fsBase = fs
  /-- The direction flag is clear. -/
  direction : u.directionFlag = false
  /-- The stack pointer. -/
  top : u.regs 4 = C.sp + 18446744073709551592#64
  /-- The checker. -/
  this : u.regs 7 = C.checker
  /-- The signature. -/
  sigArg : u.regs 6 = sig
  /-- Its length. -/
  lenArg : u.regs 2 = len
  /-- The key. -/
  keyArg : u.regs 1 = C.data
  /-- The length of the key. -/
  keyLen : u.regs 8 = 32
  /-- The signature version is TAPROOT. -/
  version : u.regs 9 = 2
  /-- The return link and the two arguments on the stack. -/
  pushed : Cells u.mem C.sp [(18446744073709551592#64, 8, back),
    (18446744073709551600#64, 8, C.sp + 528#64), (18446744073709551608#64, 8, C.err)]

end BtcLean.Impl.ISA.X86.CoreTaproot
