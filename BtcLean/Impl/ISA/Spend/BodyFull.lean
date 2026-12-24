import BtcLean.Impl.ISA.Spend.BodyRanges

/-!
  # The capacities in a Go transaction

  A Go slice has at least as much capacity as length. Code that reslices a
  script computes with its capacity.
-/

namespace BtcLean.Impl.ISA.Spend.TxRead

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- Every script of the transaction has a sufficient capacity. -/
structure Full (m : Memory) (base : Word) : Prop where
  /-- The unlocking scripts. -/
  unlock : ∀ j < count m (base + 8), count m (entry m (base + 8) j + 40) ≤
    (readLE m (entry m (base + 8) j + 56) 8).toNat
  /-- The locking scripts. -/
  lock : ∀ j < count m (base + 32), count m (entry m (base + 32) j + 8) ≤
    (readLE m (entry m (base + 32) j + 24) 8).toNat

end BtcLean.Impl.ISA.Spend.TxRead
