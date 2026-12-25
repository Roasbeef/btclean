import BtcLean.Impl.ISA.HeapTrailApart
import BtcLean.Impl.ISA.X86.FrameState
import BtcLean.Impl.ISA.X86.InterpreterReader
import BtcLean.Impl.ISA.X86.ProgramMatchCode
import BtcLean.Impl.ISA.X86.ScriptHashInput

/-!
  # A call of IsWitnessProgram on x86-64

  IsWitnessProgram reads a script, and stores the version and the program.

  Checked claims:
  * This module states a condition. It has no theorem.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked

/-- The stack that a call uses. -/
def matchShape : FrameShape := ⟨4104, 80⟩

/-- What the function writes for its caller: the vector and the version. -/
def matchRest (vec dst : Word) : List (Word × Nat) := [(vec, 24), (dst, 4)]

/-- A call of IsWitnessProgram. -/
structure MatchEntry (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory)
    (fs sp script data vec dst back : Word) (g : Nat → Word) (code : List UInt8)
    (mine : List (Word × Nat)) (k : Nat) (u : State) : Prop where
  /-- The program counter. -/
  pc : u.pc = programEntry
  /-- The stack pointer. -/
  top : u.regs 4 = sp + 72#64
  /-- The thread base. -/
  tls : u.fsBase = fs
  /-- The direction flag is clear. -/
  direction : u.directionFlag = false
  /-- The caller's registers. -/
  saved : ∀ j ∈ calleeSaved, u.regs j = g j
  /-- The return address. -/
  link : readLE u.mem (sp + 72#64) 8 = back
  /-- The caller is a user program. -/
  user : back.toNat < 2 ^ 47
  /-- The first argument is the script. -/
  scriptArg : u.regs 7 = script
  /-- The second argument is the place for the version. -/
  versionArg : u.regs 6 = dst
  /-- The third argument is the vector. -/
  vectorArg : u.regs 2 = vec
  /-- The vector is empty. -/
  empty : readLE u.mem vec 8 = 0
  /-- The script is in use and does not overlap what the function changes. -/
  input : ScriptInput p H u.mem (matchShape.range sp :: matchRest vec dst) script data code
  /-- The vector is not at the place for the version. -/
  apart : Apart (vec, 24) (dst, 4)
  /-- The storage. -/
  work : HeapWork H S base u.mem mine k

end BtcLean.Impl.ISA.X86.ScriptHash
