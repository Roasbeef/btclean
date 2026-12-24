import BtcLean.Impl.ISA.RV64.WitnessHashFrame

/-!
  # A control point in RV64 SignatureHash

  Between calls the routine keeps its live pointers in callee-saved
  registers. A point records them with the program counter, the stack
  and a bound on every byte changed so far.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.WitnessHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (Service library saved)

set_option maxRecDepth 65536

/-- The routine's control state at a fixed offset, with a bound on all
bytes changed since the memory `m`. -/
structure Point (sp : Word) (m : Memory) (rs : List (Word × Nat)) (g : Nat → Word)
    (off : Word) (t : State) : Prop where
  /-- The program counter in SignatureHash. -/
  pc : t.pc = here + off
  /-- The stack pointer is at the bottom of the frame. -/
  top : t.regs 2 = sp
  /-- The live pointers in callee-saved registers. -/
  kept : ∀ j ∈ saved, t.regs j = g j
  /-- Only the listed ranges have changed. -/
  mem : Changes rs m t.mem

end BtcLean.Impl.ISA.RV64.Eval.WitnessHash
