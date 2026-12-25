import BtcLean.Impl.ISA.X86.MultisigBegin

/-!
  # The first loop of btcd's opcodeCheckMultiSig on x86-64

  The loop moves the keys from the main stack to a table. The key next to the
  top goes to the first row.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Multisig (Call Rows)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The words of the frame that no loop changes. -/
abbrev fixedWords (c : Call) : Fields :=
  [(216, 8, word c.keys.length), (336, 8, c.vm + 288), (632, 8, c.vm), (592, 8, c.back)]

/-- The head of the loop after `i` keys. -/
structure Taking (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp : Word) (depth : Nat)
    (c : Call) (start first : Memory) (table : Word) (cost i : Nat) (s : State) : Prop where
  /-- Execution is at the head of the loop. -/
  run : Runs (here + 644) sp c.thread s
  /-- The registers of the loop. -/
  regs : TakingRegs c.vm table c.keys.length i s.regs
  /-- The facts between two steps. -/
  paused : Paused p H I sp depth c start first
    (c.below + (c.sigs.length + 2 + (c.keys.length - i))) (c.ops + c.keys.length) cost
    (fixedWords c) s.mem
  /-- The table belongs to the opcode. -/
  block : Block p H I sp c.vm depth table (24 * c.keys.length) s.mem
  /-- The opcode got it after its entry, or it is a buffer of the frame. -/
  placed : Placed H sp first table (24 * c.keys.length)
  /-- The keys that were taken. -/
  taken : Rows table c.keys i s.mem
  /-- The limit of the loop. -/
  limit : i ≤ c.keys.length

end BtcLean.Impl.ISA.X86.Multisig
