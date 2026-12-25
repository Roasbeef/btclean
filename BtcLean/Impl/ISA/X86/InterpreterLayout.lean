import BtcLean.Impl.ISA.X86.InterpreterStage

/-!
  # Where EvalScript keeps its data on x86-64

  The two stacks and the last payload lie in blocks of the heap. A layout
  names these blocks and what they hold.

  Checked claims:
  * This module only has definitions.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Core

/-- The blocks of the interpreter and their contents. -/
structure Layout where
  /-- The block of the payload. -/
  old : Word
  /-- Its size. -/
  room : Nat
  /-- The payload. -/
  last : List UInt8
  /-- The block with the headers of the main stack. -/
  out : Word
  /-- The number of headers that fit. -/
  cap : Nat
  /-- The elements of the main stack, the top element last. -/
  rows : List StackRow
  /-- The block with the headers of the alternative stack. -/
  altOut : Word
  /-- The number of headers that fit. -/
  altCap : Nat
  /-- The elements of the alternative stack, the top element last. -/
  altRows : List StackRow

/-- Another payload and another main stack with the same alternative stack. -/
def Layout.main (L : Layout) (old : Word) (room : Nat) (last : List UInt8) (out : Word) (cap : Nat)
    (rows : List StackRow) : Layout :=
  ⟨old, room, last, out, cap, rows, L.altOut, L.altCap, L.altRows⟩

/-- The blocks of the alternative stack. -/
def Layout.altBlocks (L : Layout) : List (Word × Nat) := stackBlocks L.altOut L.altCap L.altRows

/-- The blocks of the payload and the main stack. -/
def Layout.blocks (L : Layout) : List (Word × Nat) := stageBlocks L.old L.room L.out L.cap L.rows []

end BtcLean.Impl.ISA.X86.Interpreter
