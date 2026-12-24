import BtcLean.Impl.ISA.RV64.ExecuteWorldMoves

/-!
  # The end of a script on RV64

  Checked claims:
  * This module states what holds when Step has ignored the error of DropN at
    the end of a script.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute

/-- The state `u` in Step after the last opcode of a script. The memory `heap`
is the one after that opcode. -/
structure Ended (p : Permissions) (H : GoHeap) (I : Word → Prop) (m heap : Memory)
    (old g vm pair main : Word) (depth : Nat) (u : State) : Prop where
  /-- DropN has returned. -/
  pc : u.pc = btcdRV64EngineStepBase + 292
  /-- Step's stack pointer. -/
  stack : u.regs 2 = base old
  /-- The goroutine. -/
  thread : u.regs 27 = g
  /-- The premises of the loop. -/
  world : World p H I u.mem old g vm pair main depth
  /-- The inputs are unchanged. -/
  frame : GoFrame p H ⟨base old, depth, 392⟩ g I m u.mem
  /-- The error took one object. -/
  grown : H.Grown (H.charge 24) m u.mem
  /-- The engine is unchanged apart from the opcode index. -/
  engine : ∀ off k, off + k ≤ 440 → off + k ≤ 160 ∨ 168 ≤ off →
    readLE u.mem (vm + word off) k = readLE heap (vm + word off) k
  /-- The stack is unchanged. -/
  items : ∀ off k, off + k ≤ 24 * 1003 →
    readLE u.mem (main + word off) k = readLE heap (main + word off) k
  /-- Step's frame is unchanged. -/
  slots : ∀ off, off + 8 ≤ 392 →
    readLE u.mem (base old + word off) 8 = readLE heap (base old + word off) 8

end BtcLean.Impl.ISA.RV64.ScriptHash
