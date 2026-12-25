import BtcLean.Impl.ISA.X86.MultisigWalked

/-!
  # The script code before the walk of btcd's opcodeCheckMultiSig on x86-64

  The opcode reaches this state after the removal of the signatures from a
  legacy script, and directly for a version-zero witness program.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Multisig (Call)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The registers hold the final script code. -/
structure Trimmed (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp : Word) (depth : Nat)
    (c : Call) (flags : Script.Flags) (start first : Memory) (t : Taken) (cost : Nat) (s : State) :
    Prop where
  /-- Execution is before the walk. -/
  run : Runs (here + 2139) sp c.thread s
  /-- The engine and the number of signatures. -/
  regs : s.regs 0 = c.vm ∧ s.regs 11 = word c.sigs.length
  /-- The slice of the script code. -/
  slice : s.regs 2 = t.src ∧ s.regs 10 = word t.code.length ∧ s.regs 9 = word t.cap
  /-- The tables and the bytes of the script code. -/
  walked : Walked p H I sp depth c flags start first t cost (poppedWords c t.keys t.sigs) s.mem

end BtcLean.Impl.ISA.X86.Multisig
