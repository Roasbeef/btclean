import BtcLean.Impl.ISA.RV64.Chain.Go.BoxCache

/-!
  # The caches behind a function that asks for ids

  A function that hashes all transactions of a block fills the caches of the
  structures btcutil.Tx. It allocates the values.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)

/-- What a function that asks for ids does with the caches. The new objects are `new`. -/
structure NewCaches (G : Program) (m : Memory) (hs : List (Word × Nat)) (bs : List Word)
    (txs : List Tx) (new : List (Word × Nat)) (heap : Memory) : Prop where
  /-- The new objects are new. -/
  fresh : ∀ s ∈ new, Fresh G m heap [] s
  /-- The caches are right. -/
  caches : List.Forall₂ (Caches G heap (hs ++ new)) bs txs

end BtcLean.Impl.ISA.RV64.Go
