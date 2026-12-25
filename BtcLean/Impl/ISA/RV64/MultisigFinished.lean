import BtcLean.Impl.ISA.RV64.MultisigWalked

/-!
  # The end of the walk of btcd's RV64 opcodeCheckMultiSig

  The walk ends when no signature is left or when fewer keys than signatures
  are left. A register then holds the number of signatures that are left.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Call)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The state after the walk with `left` signatures that no key has signed. -/
structure Finished (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp : Word) (depth : Nat)
    (c : Call) (flags : Script.Flags) (start : Memory) (keys sigs : Word) (recs : List Word)
    (src : Word) (cap : Nat) (code : List UInt8) (cost left : Nat) (s : State) : Prop where
  /-- Execution is at the test of the answer. -/
  pc : s.pc = btcdRV64OpCheckMultiSigBase + 2438
  /-- The frame. -/
  stack : s.regs 2 = sp
  /-- The goroutine. -/
  thread : s.regs 27 = c.thread
  /-- The engine. -/
  engine : s.regs 10 = c.vm
  /-- The size of a slice. -/
  width : s.regs 7 = 24
  /-- The number of signatures that are left. -/
  rest : s.regs 18 = word left
  /-- There are at most as many as the opcode has taken. -/
  few : left ≤ c.sigs.length
  /-- The memory. -/
  memory : Walked p H I sp depth c flags start keys sigs recs src cap code cost
    (walkWords c keys sigs src cap code.length) s.mem

end BtcLean.Impl.ISA.RV64.Multisig
