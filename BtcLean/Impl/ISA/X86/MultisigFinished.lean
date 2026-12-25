import BtcLean.Impl.ISA.X86.MultisigHead

/-!
  # The end of the walk of btcd's opcodeCheckMultiSig on x86-64

  This record states where the opcode is after the walk. The next instructions
  depend on whether every signature has its key.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Impl.Btcd.RiscV (Memory Word)
open BtcLean.Impl.ISA.Multisig (Call)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The state after the walk with `left` signatures that no key has signed. -/
structure Finished (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp : Word) (depth : Nat)
    (c : Call) (flags : Script.Flags) (start first : Memory) (t : Taken) (cost left : Nat)
    (s : State) : Prop where
  /-- The place depends on the answer. -/
  run : Runs (if left = 0 then here + 3784 else here + 3757) sp c.thread s
  /-- The engine. -/
  engine : s.regs 0 = c.vm
  /-- The number of signatures that are left. -/
  rest : s.regs 1 = word left
  /-- There are at most as many as the opcode has taken. -/
  few : left ≤ c.sigs.length
  /-- The memory. -/
  memory : Walked p H I sp depth c flags start first t cost (walkWords c t) s.mem

end BtcLean.Impl.ISA.X86.Multisig
