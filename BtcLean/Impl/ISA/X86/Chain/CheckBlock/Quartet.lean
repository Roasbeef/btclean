import BtcLean.Impl.ISA.RV64.Chain.Texts

/-!
  # The type `Quartet`

  This type belongs to `TxFail.lean`:
  the rejection of a block with a bad transaction in CheckBlock of Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckBlock

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Chain (Text)

/-- The four strings of the first half. -/
structure Quartet (r : Nat → Word) (x y z t : Text) : Prop where
  /-- The reason of the transaction. -/
  x1 : x.at_ = r 4 - 128#64
  /-- The message of the transaction. -/
  y1 : y.at_ = r 4 - 96#64
  /-- The copy of this message. -/
  z1 : z.at_ = r 4 - 200#64
  /-- The text of the hash. -/
  t1 : t.at_ = r 4 - 232#64
  /-- They are short. -/
  small : x.size + 1 ≤ 57344 ∧ y.size + 1 ≤ 57344 ∧ z.size + 1 ≤ 57344 ∧ t.size + 1 ≤ 57344

end BtcLean.Impl.ISA.X86.Chain.CheckBlock
