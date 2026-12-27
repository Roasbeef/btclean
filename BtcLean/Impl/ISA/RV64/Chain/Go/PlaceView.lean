import BtcLean.Impl.ISA.RV64.Chain.Go.Program

/-!
  # Maps from ids to positions in btcd's memory

  btcd keeps the positions of the transactions of a block in a map of the type
  `map[chainhash.Hash]int`. The proofs do not look inside the map. They only use a relation
  between the memory and the contents.

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)

/-- How the runtime stores a map from ids to positions. -/
structure PlaceView where
  /-- The map at `p` gives `f k` for the key `k`. It lies in the ranges `ms` and has at most
  `n` keys. -/
  holds : (m : Memory) → (p : Word) → (ms : List (Word × Nat)) →
    (f : List (BitVec 8) → Option Word) → (n : Nat) → Prop
  /-- One more key takes at most this much from the heap for a map with `n` keys. -/
  total : Nat → Nat

end BtcLean.Impl.ISA.RV64.Go
