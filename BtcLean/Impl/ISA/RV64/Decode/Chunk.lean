import BtcLean.Impl.ISA.RV64.Chain.Go.Given

/-!
  # The chunks of a script buffer

  The decoder of btcd stores the scripts of one transaction in chunks of four
  sizes. A chunk is a slice header with three words and an array of bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word)

/-- A chunk of memory for scripts. -/
structure Chunk where
  /-- The address of the slice header. -/
  box : Word
  /-- The address of the array. -/
  data : Word
  /-- The size of the array. -/
  size : Nat

/-- The four sizes. -/
def chunkSize : Nat → Nat
  | 0 => 16384
  | 1 => 131072
  | 2 => 1048576
  | _ => 4194304

/-- The memory of a chunk. -/
def Chunk.ranges (c : Chunk) : List (Word × Nat) := [(c.box, 24), (c.data, c.size)]

end BtcLean.Impl.ISA.RV64.Decode
