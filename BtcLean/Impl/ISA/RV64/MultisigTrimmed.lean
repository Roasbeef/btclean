import BtcLean.Impl.ISA.RV64.MultisigWalked

/-!
  # The script code before the walk of btcd's RV64 opcodeCheckMultiSig

  The opcode reaches this state after the removal of the signatures from a
  legacy script, and directly for a version-zero witness program.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Call)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The registers hold the final script code. -/
structure Trimmed (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp : Word) (depth : Nat)
    (c : Call) (flags : Script.Flags) (start : Memory) (keys sigs : Word) (recs : List Word)
    (src : Word) (cap : Nat) (code : List UInt8) (cost : Nat) (s : State) : Prop where
  /-- Execution is before the walk. -/
  pc : s.pc = btcdRV64OpCheckMultiSigBase + 1544
  /-- The frame, the goroutine and the engine. -/
  base : s.regs 2 = sp ∧ s.regs 27 = c.thread ∧ s.regs 10 = c.vm
  /-- The size of a slice, the number of signatures and their table. -/
  fixed : s.regs 7 = 24 ∧ s.regs 12 = word c.sigs.length ∧ s.regs 16 = sigs
  /-- The slice of the script code. -/
  slice : s.regs 5 = src ∧ s.regs 6 = word code.length ∧ s.regs 8 = word cap
  /-- The tables and the bytes of the script code. -/
  walked : Walked p H I sp depth c flags start keys sigs recs src cap code cost
    (poppedWords c keys sigs) s.mem

end BtcLean.Impl.ISA.RV64.Multisig
