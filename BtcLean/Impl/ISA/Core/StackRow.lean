import BtcLean.Impl.ISA.Core.ByteVector

/-!
  # One element of the script stack

  A row names the block, the capacity and the contents of the vector that
  holds one stack element.
-/

namespace BtcLean.Impl.ISA.Core

open BtcLean.Impl.Btcd.RiscV (Word Memory)

/-- The vector of one stack element. -/
structure StackRow where
  /-- The start of its block. -/
  ptr : Word
  /-- The size of its block. -/
  cap : Nat
  /-- Its contents. -/
  bytes : List UInt8

/-- The blocks of one row. -/
def StackRow.blocks (r : StackRow) : List (Word × Nat) := scriptBlocks r.ptr r.cap

/-- The vector header at `a` belongs to this row. -/
def StackRow.At (r : StackRow) (m : Memory) (a : Word) : Prop :=
  ByteVector m a r.ptr r.cap r.bytes

end BtcLean.Impl.ISA.Core
