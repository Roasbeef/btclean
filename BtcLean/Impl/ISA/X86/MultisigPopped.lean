import BtcLean.Impl.ISA.X86.MultisigFiling

/-!
  # After the pops of btcd's opcodeCheckMultiSig on x86-64

  All operands are off the main stack and in the tables of the opcode. Next the
  opcode computes the script code.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Multisig (Call)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The words of the frame after the second loop. -/
abbrev poppedWords (c : Call) (keys sigs : Word) : Fields :=
  (112, 8, word c.sigs.length) :: (280, 8, sigs) :: filingWords c keys

/-- The state after the four pops. The script code is not computed yet. -/
structure Popped (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp : Word) (depth : Nat)
    (c : Call) (flags : Script.Flags) (start first : Memory) (keys sigs : Word) (cost : Nat)
    (recs : List Word) (s : State) : Prop where
  /-- Execution is after the test of the extra item. -/
  run : Runs (here + 1804) sp c.thread s
  /-- The engine. -/
  engine : s.regs 0 = c.vm
  /-- The facts between two steps. -/
  paused : Paused p H I sp depth c start first c.below (c.ops + c.keys.length) cost
    (poppedWords c keys sigs) s.mem
  /-- The tables. -/
  tables : Tables p H I sp depth c flags keys sigs recs s.mem
  /-- The opcode got every record after its entry. -/
  young : ∀ rec ∈ recs, Placed H sp first rec 32

end BtcLean.Impl.ISA.X86.Multisig
