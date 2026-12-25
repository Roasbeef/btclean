import BtcLean.Impl.ISA.RV64.MultisigFiling

/-!
  # After the pops of btcd's RV64 opcodeCheckMultiSig

  All operands are off the main stack and in the tables of the opcode. Next the
  opcode computes the script code.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Call)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The state after the four pops. The script code is not computed yet. -/
structure Popped (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp : Word) (depth : Nat)
    (c : Call) (flags : Script.Flags) (start : Memory) (keys sigs : Word) (cost : Nat)
    (recs : List Word) (s : State) : Prop where
  /-- Execution is after the test of the extra item. -/
  pc : s.pc = btcdRV64OpCheckMultiSigBase + 1278
  /-- The frame, the goroutine and the engine. -/
  base : s.regs 2 = sp ∧ s.regs 27 = c.thread ∧ s.regs 10 = c.vm
  /-- The facts between two steps. -/
  paused : Paused p H I sp depth c start c.below (c.ops + c.keys.length) cost
    ((288, sigs) :: (128, word c.sigs.length) :: filingWords c keys) s.mem
  /-- The tables. -/
  tables : Tables p H I sp depth c flags keys sigs recs s.mem

end BtcLean.Impl.ISA.RV64.Multisig
