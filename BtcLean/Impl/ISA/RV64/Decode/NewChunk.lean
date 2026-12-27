import BtcLean.Impl.ISA.RV64.Decode.ChunkAt

/-!
  # A chunk that a pool has returned

  The pool hands out a chunk that nobody else uses. Its bytes can have any
  values.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The chunk was not in use in `m`. In `heap` the program owns it. -/
structure NewChunk (G : Program) (m heap : Memory) (c : Chunk) (i : Nat) : Prop where
  /-- It is a chunk of the class `i`. -/
  at_ : ChunkAt G heap c i
  /-- The header is new. -/
  box : Fresh G m heap [] (c.box, 24)
  /-- The array is new. -/
  data : Fresh G m heap [] (c.data, c.size)
  /-- They do not meet. -/
  apart : Apart (c.box, 24) (c.data, c.size)

end BtcLean.Impl.ISA.RV64.Decode
