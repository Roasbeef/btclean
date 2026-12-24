import BtcLean.Impl.ISA.Spend.RowPass
import BtcLean.Impl.ISA.X86.GoRuns

/-!
  # The state of an edit loop of calcSignatureHash on x86-64

  All three loops keep their counter in RAX. Each has its own list of other
  registers.
-/

namespace BtcLean.Impl.ISA.X86.Legacy

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Spend (pass)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- A loop at its test `pc` after `j` turns. The loop started in the memory
`m`, and each turn makes one edit. -/
structure Turn (pc sp g : Word) (rs : List (Nat × Word)) (edit : Nat → Memory → Memory)
    (m : Memory) (j : Nat) (t : State) : Prop where
  /-- Execution is at the test. -/
  runs : Runs pc sp g t
  /-- The counter. -/
  cursor : t.regs 0 = word j
  /-- The other registers of the loop. -/
  regs : ∀ q ∈ rs, t.regs q.1 = q.2
  /-- The visited records are edited. -/
  mem : t.mem = pass edit m j

end BtcLean.Impl.ISA.X86.Legacy
