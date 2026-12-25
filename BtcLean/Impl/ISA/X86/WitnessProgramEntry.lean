import BtcLean.Impl.ISA.X86.WitnessProgramExit

/-!
  # A call of VerifyWitnessProgram on x86-64

  The arguments are in registers.

  Checked claims:
  * This module states a condition. It has no theorem.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked

/-- A call of VerifyWitnessProgram for one version, by default version 0, with
the witness at `vec`. -/
structure ProgramEntry (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory)
    (fs : Word) (C : ProgramCall) (vec : Word) (mine : List (Word × Nat)) (k : Nat) (u : State)
    (version : Word := 0) : Prop where
  /-- The program counter. -/
  pc : u.pc = programEntry
  /-- The stack pointer. -/
  top : u.regs 4 = C.sp + 728#64
  /-- The thread base. -/
  tls : u.fsBase = fs
  /-- The direction flag is clear. -/
  direction : u.directionFlag = false
  /-- The caller's registers. -/
  saved : ∀ j ∈ calleeSaved, u.regs j = C.g j
  /-- The return address. -/
  link : readLE u.mem (C.sp + 728#64) 8 = C.back
  /-- The first argument is the witness. -/
  witnessArg : u.regs 7 = vec
  /-- The second argument is the version. -/
  versionArg : ((u.regs 6).truncate 32).zeroExtend 64 = version
  /-- The third argument is the program. -/
  programArg : u.regs 2 = C.program
  /-- The fourth argument is the flag word. -/
  flagsArg : ((u.regs 1).truncate 32).zeroExtend 64 = C.flags
  /-- The fifth argument is the checker. -/
  checkerArg : u.regs 8 = C.checker
  /-- The sixth argument is the status pointer. -/
  errArg : u.regs 9 = C.err
  /-- The storage. -/
  work : HeapWork H S base u.mem mine k

end BtcLean.Impl.ISA.X86.Witness
