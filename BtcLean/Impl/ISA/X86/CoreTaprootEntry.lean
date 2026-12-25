import BtcLean.Impl.ISA.X86.WitnessProgramStart

/-!
  # A version 1 call of x86-64 VerifyWitnessProgram

  Checked claims:
  * Apart from two arguments the call is one for version 0.
-/

namespace BtcLean.Impl.ISA.X86.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE put put_apply)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Script (SpendError)
open StackBlock (spots)
open Witness

/-- A call of VerifyWitnessProgram for version 1 outside P2SH, with the
witness at `vec`. -/
structure Entry (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory)
    (fs : Word) (C : ProgramCall) (vec : Word) (mine : List (Word × Nat)) (k : Nat) (u : State) :
    Prop where
  /-- Apart from the version in RSI, the call is one for version 0. -/
  call : ProgramEntry p H S base fs C vec mine k { u with regs := put u.regs 6 0 }
  /-- The second argument is the version. -/
  versionArg : ((u.regs 6).truncate 32).zeroExtend 64 = 1
  /-- The seventh argument is false. -/
  bareArg : (readLE u.mem (C.sp + 736#64) 4).truncate 8 = 0#8

end BtcLean.Impl.ISA.X86.CoreTaproot
