import BtcLean.Impl.ISA.RV64.Chain.Go.Activation
import BtcLean.Transaction.Tx

/-!
  # The arguments of btcd's merkle root on x86-64

  The method calcMerkleRoot gets the store, the slice of the transactions and a flag
  that asks for the ids with witnesses. The proof follows them through the run.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (Activation)

/-- One run of the method calcMerkleRoot. -/
structure RootCall where
  /-- The registers at the entry. -/
  u : Nat → Word
  /-- The memory at the entry. -/
  start : Memory
  /-- The ranges that the method may write. -/
  writes : List (Word × Nat)
  /-- The room on the heap that it may use. -/
  cost : Nat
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

/-- The call in the form of the modules for the heap and the stack. -/
abbrev RootCall.A (c : RootCall) : Activation := ⟨c.u 4, c.writes, c.cost, c.start⟩

end BtcLean.Impl.ISA.X86.Chain
