import BtcLean.Impl.ISA.RV64.ExecuteEngineKept
import BtcLean.Impl.ISA.RV64.ExecuteWorldMoves

/-!
  # One opcode of a script on RV64, with the Go heap

  Checked claims:
  * This module states what holds when an opcode is done. The premises of the
    loop then refer to the current memory.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64.Execute

/-- The state `t` after an opcode. The memory `m` is the one of the last
premises, and `before` is the one where Step started. The first `same` slots of
the stack are unchanged. -/
structure Advanced (p : Permissions) (H : GoHeap) (I : Word → Prop) (m before : Memory)
    (old g vm pair main ra data index : Word) (bytes : List UInt8)
    (depth pos cap d ordinal count cost same : Nat) (t : State) : Prop where
  /-- Step checks the stack limit next. -/
  after : PushAfter (fun x => I x ∨ H.records x) t.mem old vm main ra g data index bytes pos cap d
    ordinal count t
  /-- The premises of the loop. -/
  world : World p H I t.mem old g vm pair main depth
  /-- The inputs are unchanged. -/
  frame : GoFrame p H ⟨base old, depth, 392⟩ g I m t.mem
  /-- What the opcode took from the heap at most. -/
  grown : H.Grown cost m t.mem
  /-- The other fields of the engine are unchanged. -/
  engine : EngineKept vm before t.mem
  /-- Step has saved its pointer to the tokenizer. -/
  saved : readLE t.mem (base old + 248) 8 = vm + 176
  /-- The lower slots are unchanged. -/
  slots : PriorSlots main same before t.mem

end BtcLean.Impl.ISA.RV64.ScriptHash
