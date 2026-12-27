import BtcLean.Impl.ISA.BlockRules.CoinTable
import BtcLean.Impl.ISA.RV64.Chain.Go.Given
import BtcLean.Impl.ISA.RV64.Chain.Go.Program

/-!
  # The coin cache of btcd in memory

  The proofs about the views do not look inside the cache. They only use a relation between the
  memory and the coins.

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BlockRules

/-- How btcd stores the unspent coins. -/
structure CacheView where
  /-- The utxoCache at `c` and its database have the coins `U`. The parts that can change lie in
  the ranges `cs`. All scripts are inputs. The cache has at most `n` entries. -/
  holds : (S : Given) → (m : Memory) → (c : Word) → (cs : List (Word × Nat)) →
    (U : OutPoint → Option Coin) → (n : Nat) → Prop
  /-- Loading an entry takes at most this much from the heap for a cache with `n` entries. -/
  cost : Nat → Nat
  /-- The functions need this much stack. -/
  deep : Nat

end BtcLean.Impl.ISA.RV64.Go
