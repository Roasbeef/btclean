import BtcLean.Consensus.ChainState
import BtcLean.Impl.ISA.RV64.Chain.Go.CoinState
import BtcLean.Impl.ISA.RV64.Chain.Go.Given
import BtcLean.Impl.ISA.Symbolic.CodeImage

/-!
  # The coins of btcd in memory

  The proofs about the choice of the best chain do not look inside the coin cache,
  the database and the views. They only use relations between the memory and the
  contents.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus BtcLean.Consensus.Pow

/-- How btcd stores the coins, and which blocks its checks accept. -/
structure CoinView where
  /-- The parts of the code. -/
  Part : Type
  /-- The code of the functions that work on the coins. -/
  code : Part → CodeImage
  /-- The parameters of the proof of work. -/
  pow : PowParams
  /-- The parameters of the network. -/
  params : ChainParams
  /-- The function checkConnectBlock accepts this block behind this state. -/
  accepts : ChainState → BtcLean.Block → Prop
  /-- The coin cache behind this state has all coins that this block spends. -/
  exist : ChainState → BtcLean.Block → Prop
  /-- The objects of the BlockChain at `b` stand for the state `c`. The parts that can
  change lie in the ranges `cs`. All other parts are inputs. -/
  holds : (S : Given) → (m : Memory) → (b : Word) → (cs : List (Word × Nat)) →
    (c : CoinState) → Prop
  /-- The map from outpoints to entries at `d` is empty. It lies in the ranges
  `hs`. -/
  empty : (m : Memory) → (d : Word) → (hs : List (Word × Nat)) → Prop
  /-- A call for a block takes at most this much from the heap. The argument is the sum
  of `count` and of the size of the block. -/
  cost : Nat → Nat
  /-- The functions need this much stack. -/
  deep : Nat

end BtcLean.Impl.ISA.RV64.Go
