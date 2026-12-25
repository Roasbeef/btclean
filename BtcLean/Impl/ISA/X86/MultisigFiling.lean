import BtcLean.Impl.ISA.X86.MultisigTaking

/-!
  # The second loop of btcd's opcodeCheckMultiSig on x86-64

  The second loop moves the signatures from the main stack to new records and
  puts the addresses of the records into a table.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Multisig (Call)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The words of the frame that the second loop leaves alone. -/
abbrev filingWords (c : Call) (keys : Word) : Fields :=
  (208, 8, word c.sigs.length) :: (168, 8, word c.keys.length) :: (320, 8, keys) :: fixedWords c

/-- The registers at the head of the second loop after `i` signatures. The
table at `table` has a cell for each of the `k` signatures. -/
def FilingRegs (table : Word) (n k i : Nat) (r : Nat → Word) : Prop :=
  r 0 = table ∧ r 8 = word i ∧ r 6 = word i ∧ r 3 = word k ∧ r 1 = word k ∧ r 2 = word n

/-- The head of the loop. The opcode has a record for each word of `recs`, and
before the loop at most `cost` was taken from the heap. -/
structure Filing (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp : Word) (depth : Nat)
    (c : Call) (flags : Script.Flags) (start first : Memory) (keys sigs : Word) (cost : Nat)
    (recs : List Word) (s : State) : Prop where
  /-- Execution is at the head of the loop. -/
  run : Runs (here + 1330) sp c.thread s
  /-- The registers of the loop. -/
  regs : FilingRegs sigs c.keys.length c.sigs.length recs.length s.regs
  /-- The facts between two steps. -/
  paused : Paused p H I sp depth c start first (c.below + (1 + (c.sigs.length - recs.length)))
    (c.ops + c.keys.length) (cost + recs.length * H.charge 32) (filingWords c keys) s.mem
  /-- The tables. -/
  tables : Tables p H I sp depth c flags keys sigs recs s.mem
  /-- The opcode may store to the table of the signatures. -/
  placed : Placed H sp first sigs (8 * c.sigs.length)
  /-- The opcode got every record after its entry. -/
  young : ∀ rec ∈ recs, Placed H sp first rec 32

end BtcLean.Impl.ISA.X86.Multisig
