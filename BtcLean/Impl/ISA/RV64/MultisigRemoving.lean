import BtcLean.Impl.ISA.RV64.MultisigPopped
import BtcLean.Impl.ISA.RV64.MultisigScript

/-!
  # The removal loop of btcd's RV64 opcodeCheckMultiSig

  The opcode removes the push of each signature from the script code before it
  checks the first one.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Call Item)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The words of the frame after all pops. -/
def poppedWords (c : Call) (keys sigs : Word) : List (Nat × Word) :=
  (288, sigs) :: (128, word c.sigs.length) :: filingWords c keys

/-- The head of the loop after `i` signatures. The script code is now `code`. -/
structure Removing (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp : Word) (depth : Nat)
    (c : Call) (flags : Script.Flags) (start : Memory) (keys sigs : Word) (recs : List Word)
    (cost i : Nat) (code : List UInt8) (s : State) : Prop where
  /-- Execution is at the head of the loop. -/
  pc : s.pc = btcdRV64OpCheckMultiSigBase + 1418
  /-- The frame, the goroutine and the engine. -/
  base : s.regs 2 = sp ∧ s.regs 27 = c.thread ∧ s.regs 10 = c.vm
  /-- The next cell of the signature table and its index. -/
  place : s.regs 9 = sigs + word (8 * i) ∧ s.regs 11 = word i
  /-- The size of a slice and the signature table. -/
  fixed : s.regs 7 = 24 ∧ s.regs 16 = sigs
  /-- The slice of the script code. -/
  slice : ∃ src cap, s.regs 5 = src ∧ s.regs 6 = word code.length ∧ s.regs 8 = word cap ∧
    Scripted p H sp depth recs src cap code s.mem
  /-- The facts between two steps. -/
  paused : Paused p H I sp depth c start c.below (c.ops + c.keys.length) cost
    (poppedWords c keys sigs) s.mem
  /-- The tables. -/
  tables : Tables p H I sp depth c flags keys sigs recs s.mem

end BtcLean.Impl.ISA.RV64.Multisig
