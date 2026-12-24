import BtcLean.Impl.ISA.X86.CloneCopying
import BtcLean.Impl.ISA.X86.GoRuns

/-!
  # The test of a copy loop of shallowCopyTx on x86-64

  Both loops keep the array of records in RAX and the counter in RCX. Each
  has its own list of other registers.
-/

namespace BtcLean.Impl.ISA.X86.Clone

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Spend (TableCopy)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- A loop at its test `pc` after `j` turns. -/
structure Turn (p : Permissions) (H : GoHeap) (L : Layout) (sp g : Word) (depth : Nat)
    (I : Word → Prop) (start mem heap : Memory) (l : Fields) (cost : Nat) (c : TableCopy)
    (pc : Word) (rs : List (Nat × Word)) (j : Nat) (t : State) : Prop where
  /-- Execution is at the test. -/
  runs : Runs pc sp g t
  /-- The array of records. -/
  row : t.regs 0 = c.rows
  /-- The counter. -/
  cursor : t.regs 1 = word j
  /-- The other registers of the loop. -/
  regs : ∀ q ∈ rs, t.regs q.1 = q.2
  /-- The memory. -/
  copying : Copying p H L sp g depth I start mem heap l cost c j t.mem

end BtcLean.Impl.ISA.X86.Clone
