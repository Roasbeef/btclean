import BtcLean.Impl.ISA.X86.MultisigPopped

/-!
  # The removal loop of btcd's opcodeCheckMultiSig on x86-64

  The opcode removes the push of each signature from the script code before it
  checks the first one.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Multisig (Call)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The head of the loop after `i` signatures. The script code is now `code`. -/
structure Removing (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp : Word) (depth : Nat)
    (c : Call) (flags : Script.Flags) (start first : Memory) (keys sigs : Word) (recs : List Word)
    (cost i : Nat) (code : List UInt8) (s : State) : Prop where
  /-- Execution is at the head of the loop. -/
  run : Runs (here + 1976) sp c.thread s
  /-- The engine and the number of signatures that are done. -/
  regs : s.regs 0 = c.vm ∧ s.regs 1 = word i
  /-- The slice of the script code. -/
  slice : ∃ src cap, s.regs 2 = src ∧ s.regs 10 = word code.length ∧ s.regs 9 = word cap ∧
    Scripted p H sp depth recs src cap code s.mem
  /-- The facts between two steps. -/
  paused : Paused p H I sp depth c start first c.below (c.ops + c.keys.length) cost
    (poppedWords c keys sigs) s.mem
  /-- The tables. -/
  tables : Tables p H I sp depth c flags keys sigs recs s.mem
  /-- The opcode got every record after its entry. -/
  young : ∀ rec ∈ recs, Placed H sp first rec 32

end BtcLean.Impl.ISA.X86.Multisig
