import BtcLean.Impl.ISA.RV64.MultisigTables

/-!
  # The second loop of btcd's RV64 opcodeCheckMultiSig

  The second loop moves the signatures from the main stack to new records and
  puts the addresses of the records into a table.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Call Item)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The words of the frame that the second loop leaves alone. -/
def filingWords (c : Call) (keys : Word) : List (Nat × Word) :=
  (184, word c.keys.length) :: (328, keys) :: (224, word c.sigs.length) :: fixedWords c

/-- The head of the loop. The opcode has a record for each word of `recs`, and
before the loop at most `cost` was taken from the heap. -/
structure Filing (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp : Word) (depth : Nat)
    (c : Call) (flags : Script.Flags) (start : Memory) (keys sigs : Word) (cost : Nat)
    (recs : List Word) (s : State) : Prop where
  /-- Execution is at the head of the loop. -/
  pc : s.pc = btcdRV64OpCheckMultiSigBase + 938
  /-- The frame and the goroutine. -/
  base : s.regs 2 = sp ∧ s.regs 27 = c.thread
  /-- The number of signatures and the number of cells in use. -/
  counts : s.regs 6 = word c.sigs.length ∧ s.regs 8 = word recs.length ∧
    s.regs 9 = word recs.length
  /-- The table and its number of cells. -/
  table : s.regs 10 = sigs ∧ s.regs 12 = word c.sigs.length
  /-- The facts between two steps. -/
  paused : Paused p H I sp depth c start (c.below + (1 + (c.sigs.length - recs.length)))
    (c.ops + c.keys.length) (cost + recs.length * H.charge 32) (filingWords c keys) s.mem
  /-- The tables. -/
  tables : Tables p H I sp depth c flags keys sigs recs s.mem

end BtcLean.Impl.ISA.RV64.Multisig
