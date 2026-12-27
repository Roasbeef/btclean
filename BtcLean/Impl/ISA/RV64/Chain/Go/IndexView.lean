import BtcLean.Impl.ISA.RV64.Chain.Go.Returned
import Mathlib.Data.Finset.Basic

/-!
  # The maps of btcd's block index in memory

  The index has a map from the hash of a block to the address of its node. It
  also has a set with the nodes that the database does not have yet. The proofs
  do not look inside these maps. They only use relations between the memory and
  the contents.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)

/-- How the runtime stores the maps of the index. -/
structure IndexView where
  /-- The map at `p` gives the address `f k` for the key `k`. It is zero for a key
  that the map does not have. The map lies in the ranges `ms` and has at most `n`
  keys. -/
  nodes : (m : Memory) → (p : Word) → (ms : List (Word × Nat)) →
    (f : List (BitVec 8) → Word) → (n : Nat) → Prop
  /-- The map at `d` has the addresses `K` as its keys. It lies in the ranges
  `hs`. -/
  marks : (m : Memory) → (d : Word) → (hs : List (Word × Nat)) → (K : Finset Word) → Prop
  /-- The iterator at `a` still has to visit these keys of a set that lies in the
  ranges `hs`. -/
  visits : (m : Memory) → (a : Word) → (hs : List (Word × Nat)) → (todo : List Word) → Prop
  /-- One more key takes at most this much from the heap for a map with `n`
  keys. -/
  total : Nat → Nat
  /-- The database can report an error. -/
  fails : Prop

end BtcLean.Impl.ISA.RV64.Go
