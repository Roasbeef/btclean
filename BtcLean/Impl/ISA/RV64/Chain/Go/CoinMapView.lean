import BtcLean.Impl.ISA.RV64.Chain.Go.Program

/-!
  # Maps from outpoints to addresses in btcd's memory

  btcd keeps coins in maps of the type `map[wire.OutPoint]*UtxoEntry`. The proofs do not look
  inside these maps. They only use a relation between the memory and the contents.

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)

/-- How the runtime stores a map from outpoints to addresses. -/
structure CoinMapView where
  /-- The map at `p` gives `f k` for the key `k`. It lies in the ranges `ms` and has at most
  `n` keys. -/
  holds : (m : Memory) → (p : Word) → (ms : List (Word × Nat)) →
    (f : List (BitVec 8) → Option Word) → (n : Nat) → Prop
  /-- One more key takes at most this much from the heap for a map with `n` keys. -/
  total : Nat → Nat

end BtcLean.Impl.ISA.RV64.Go
