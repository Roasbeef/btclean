import BtcLean.Impl.ISA.X86.WitnessHashFrame

/-!
  # A control point in x86-64 SignatureHash

  Between calls the routine keeps its live pointers in callee-saved
  registers. A point records them with the program counter, the stack
  and a bound on every byte changed so far.
-/

namespace BtcLean.Impl.ISA.X86.Eval.WitnessHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open CoreSha (Service)

set_option maxRecDepth 65536

/-- The registers that every service returns unchanged. -/
def saved : List Nat := [3, 5, 12, 13, 14, 15]

/-- The routine's control state at a fixed offset, with a bound on all
bytes changed since the memory `m`. -/
structure Point (sp fs : Word) (m : Memory) (rs : List (Word × Nat)) (g : Nat → Word)
    (off : Word) (t : State) : Prop where
  /-- The program counter in SignatureHash. -/
  pc : t.pc = here + off
  /-- The stack pointer is at the bottom of the frame. -/
  top : t.regs 4 = sp
  /-- The live pointers in callee-saved registers. -/
  kept : ∀ j ∈ saved, t.regs j = g j
  /-- The thread base. -/
  tls : t.fsBase = fs
  /-- The direction flag is clear. -/
  direction : t.directionFlag = false
  /-- Only the listed ranges have changed. -/
  mem : Changes rs m t.mem

end BtcLean.Impl.ISA.X86.Eval.WitnessHash
