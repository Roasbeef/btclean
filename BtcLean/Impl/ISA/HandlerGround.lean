import BtcLean.Impl.ISA.GoFrame

/-!
  # What stays the same during an opcode function

  The numeric and hash opcodes read and write the main stack of the engine.
  This module names the values that no step of such an opcode changes: the
  access rights, the view of the Go heap, the goroutine, the inputs, the
  engine and the rows of its main stack.

  The module has only definitions.
-/

namespace BtcLean.Impl.ISA.Handler

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- The ranges that a routine on the main stack may change: `n` bytes of
argument slots, the depth and the rows. -/
def spots (vm main : Word) (rows : Nat) (slots : Word) (n : Nat) : List (Word × Nat) :=
  [(slots, n), (vm + 296, 8), (main, 24 * rows)]

/-- What stays the same during an opcode function. -/
structure Ground where
  /-- The access rights. -/
  p : Permissions
  /-- The view of the Go runtime on its heap. -/
  H : GoHeap
  /-- The goroutine. -/
  g : Word
  /-- The inputs. -/
  I : Word → Prop
  /-- The memory with the values of the inputs. -/
  start : Memory
  /-- The engine. -/
  vm : Word
  /-- The rows of the main stack. -/
  main : Word
  /-- Their number. -/
  rows : Nat

end BtcLean.Impl.ISA.Handler
