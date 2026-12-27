import BtcLean.Impl.ISA.RV64.Chain.Go.Activation
import BtcLean.Transaction.Tx

/-!
  # The arguments of btcd's merkle root

  The method calcMerkleRoot gets the store, the slice of the transactions and a flag
  that asks for the ids with witnesses. The proof follows them through the run.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open Go

/-- One run of the method calcMerkleRoot. -/
structure RootCall where
  /-- The call. -/
  A : Activation
  /-- The stack pointer of the method. -/
  sp : Word
  /-- The return address. -/
  back : Word
  /-- The store. -/
  s : Word
  /-- The array of pointers to the structures btcutil.Tx. -/
  a : Word
  /-- The flag for the ids with witnesses. -/
  witness : Bool
  /-- These structures. -/
  bs : List Word
  /-- Their transactions. -/
  txs : List Tx
  /-- The objects with cached values before the call. -/
  hs : List (Word × Nat)

end BtcLean.Impl.ISA.RV64.Chain
