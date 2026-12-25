import BtcLean.Impl.ISA.StackImages
import BtcLean.Impl.ISA.StackMoves
import BtcLean.Impl.ISA.X86.GoBoxes
import BtcLean.Impl.ISA.X86.PopRun
import BtcLean.Impl.ISA.X86.SliceCopy
import BtcLean.Impl.ISA.X86.StackStage

/-!
  # The blocks of btcd's nipN on x86-64

  nipN removes the item at an index. It checks the index against the length
  first, and it returns an error for an index outside the stack.
-/

namespace BtcLean.Impl.ISA.X86.Nip

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.ScriptStack (Owned Holds ranges)
open BtcLean.Impl.ISA.Spend (ErrorAt)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Pop (here layout)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {rs : List (Word × Nat)} {sp g stk main link : Word}
  {depth slots cost : Nat} {I : Word → Prop} {start first : Memory} {xs hi lo : List Item}
  {x : Item} {i : Int} {s : State}

/-- The index is outside the stack, or the routine goes on with it. -/
theorem check
    (b : StackStage p H layout rs sp g depth I start first stk main slots [(136, 8, link)] cost xs
      s.mem)
    (code : Linked p I start (here, btcdAMD64NipN)) (user : Canonical p)
    (run : Runs here (sp + word 136) g s) (at_ : s.regs 0 = stk)
    (index : ((s.regs 3).truncate 32).toInt = i) :
    CheckedArrives p s fun u => Kept p H layout sp g depth I start s.mem [(136, 8, link)] 0 u.mem ∧
      u.regs 0 = stk ∧ u.regs 3 = s.regs 3 ∧
      ((i < 0 ∨ (xs.length : Int) ≤ i) ∧ Runs (here + 40) sp g u ∨
        (0 ≤ i ∧ i < xs.length) ∧ Runs (here + 110) sp g u ∧ u.regs 6 = word xs.length) := by
  have ex := code.1
  have k := b.stage.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_deep user code k text run 136 128 8 [(136, 8, link)]
  trace_state
  sorry

end BtcLean.Impl.ISA.X86.Nip
