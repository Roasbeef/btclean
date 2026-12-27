import BtcLean.Impl.ISA.RV64.Parse.RowSpot

/-!
  # The end of a reader of a vector on RV64

  Checked claims:
  * `RowsLoop.done`: when no record is left, the vector represents the list that
    the decoder of the specification gives.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b h d : Word}
  {size low deep w c : Nat} {bs rest tail : List UInt8} {m heap : Memory} {r : Nat → Word}
  {α : Type} [Codec α] {L : Layout α} {xs : List α} {x : UInt64}

/-- The finished vector. -/
theorem RowsLoop.done (s : RowsLoop p lib H cell kind v L r m a b h size low deep w x.toNat tail d
      xs.length c xs 0 rest heap) (eight : L.step % 8 = 0) (found : readSize bs = some (x, tail)) :
    ∃ y : CountedList α, Codec.decode bs = some (y, rest) ∧
      Made H (vectorLayout L) (H.taken m) h y.val heap := by
  obtain ⟨y, rfl, decoded⟩ := counted_done found s.progress.finish
  refine ⟨y, decoded, made_vector eight s.first s.last (s.rows.away fun z own => .inl own) s.block.low
    s.block.owned.toShown s.block.taken s.block.fresh⟩

end BtcLean.Impl.ISA.RV64.Parse
