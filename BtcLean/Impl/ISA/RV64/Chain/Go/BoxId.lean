import BtcLean.Impl.ISA.RV64.Chain.Go.BoxCache

/-!
  # The id of one transaction of a block

  The methods Hash and WitnessHash of btcutil.Tx return a pointer to a cached value.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic

/-- What Hash or WitnessHash of one structure does with the caches of all. -/
structure BoxId (G : Program) (hs : List (Word × Nat)) (h : Hash256) (new : List (Word × Nat))
    (q : Nat → Word) (heap : Memory) : Prop where
  /-- The result is one of the objects. -/
  mem : (q 10, 32) ∈ hs ++ new
  /-- It can be read. -/
  shown : Shown G.p.readable 1 (q 10, 32)
  /-- It has the hash. -/
  value : Symbolic.Bytes heap (q 10) h.bytes

end BtcLean.Impl.ISA.RV64.Go
