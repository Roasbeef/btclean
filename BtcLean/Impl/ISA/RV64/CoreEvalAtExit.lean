import BtcLean.Impl.ISA.RV64.CoreEvalLayout
import BtcLean.Impl.ISA.RV64.CoreEvalSite
import BtcLean.Impl.ISA.RV64.CoreEvalTokenRead

/-!
  # The common exit of EvalScript on RV64

  All paths join at one exit. This names the registers that the exit reads.

  Checked claims:
  * The position of the script reader does not matter there.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word State)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The registers at the common exit. -/
structure AtExit (E : EvalCall) (L : Layout) (v : State) : Prop where
  /-- The program counter. Without an element on the alternative stack the
  code may skip their release. -/
  pc : v.pc = evalEntry + 538 ∨ v.pc = evalEntry + 570 ∧ L.altRows = []
  /-- The stack pointer. -/
  top : v.regs 2 = E.sp
  /-- The global pointer. -/
  global : v.regs 3 = E.g 3
  /-- The thread pointer. -/
  thread : v.regs 4 = E.g 4
  /-- The end of the headers of the alternative stack. -/
  last : v.regs 25 = L.altOut + word (24 * L.altRows.length)
  /-- Their start. -/
  first : v.regs 26 = L.altOut

/-- The exit does not read the position of the reader. -/
theorem AtExit.at_ {E : EvalCall} {L : Layout} {v : State} (h : AtExit E L v) (z : Word) :
    AtExit (E.at_ z) L v :=
  ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩

end BtcLean.Impl.ISA.RV64.CoreEval
