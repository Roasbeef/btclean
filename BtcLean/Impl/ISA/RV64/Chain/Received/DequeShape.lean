import BtcLean.Impl.Btcd.RiscV.Instruction

/-!
  # The blocks of a `std::deque` of pointers

  A deque of libstdc++ keeps its elements in chunks of 64 pointers. A table has the addresses of
  the chunks. The elements start at a position in the first chunk.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The table of a deque, its chunks and the place of the first element. -/
structure DequeShape where
  /-- The address of the table. -/
  table : Word
  /-- The number of entries of the table. -/
  size : Nat
  /-- The index in the table of the first chunk. -/
  base : Nat
  /-- The chunks in order. -/
  chunks : List Word
  /-- The position of the first element in the first chunk. -/
  offset : Nat

/-- The address of the chunk with the index `n`. -/
def DequeShape.chunk (s : DequeShape) (n : Nat) : Word := s.chunks[n]?.getD 0#64

/-- The address of the slot with the position `k`, counted from the start of the first chunk. -/
def DequeShape.slot (s : DequeShape) (k : Nat) : Word :=
  s.chunk (k / 64) + BitVec.ofNat 64 (8 * (k % 64))

end BtcLean.Impl.ISA.RV64.Chain
