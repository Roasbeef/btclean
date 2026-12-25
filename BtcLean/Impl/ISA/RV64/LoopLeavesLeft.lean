import BtcLean.Impl.ISA.LoopVerdict
import BtcLean.Impl.ISA.RV64.FinalCheck
import BtcLean.Impl.ISA.RV64.LoopTurns

/-!
  # The record `Left`

  The loop returned to its caller. The result is nil if and only if the stack
  meets the rule.

  Checked claims:
  * The rule on the items of the memory.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

/-- The rule on the items of the memory. -/
theorem passes_iff {clean : Bool} {items : List Item} :
    Passes clean items ↔ TopTrue clean (items.map Item.bytes) := by
  cases items with
  | nil => exact Iff.rfl
  | cons x rest => simp [Passes, TopTrue]

/-- The loop returned to its caller. The result is nil if and only if the stack
meets the rule. -/
structure Left (j : Job) (w : Turn) (link : Word) (clean : Bool) (stack : List (List UInt8))
    (m : Memory) (t : State) : Prop where
  /-- The return address. -/
  pc : t.pc = link &&& ~~~1
  /-- The stack pointer. -/
  sp : t.regs 2 = w.a.sp + 24
  /-- The goroutine. -/
  thread : t.regs 27 = w.g
  /-- The verdict. -/
  verdict : t.regs 10 = 0 ↔ TopTrue clean stack
  /-- The changes. -/
  spent : ∃ cost, GoSpent j.H w.a.sp (turnWords j.pl) cost m t.mem

variable {j : Job} {lib : Library} {w : Turn} {m : Memory} {t : State} {link : Word}
  {clean : Bool}

end BtcLean.Impl.ISA.RV64.Loop
