import BtcLean.Impl.ISA.RV64.Chain.CoreModel.Images
import BtcLean.Impl.ISA.RV64.Chain.Objects.VectorAt
import BtcLean.Impl.ISA.Symbolic.Number

/-!
  # The type `Holds`

  This type belongs to `Coded.lean`:
  values as bytes in the memory of the model.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CoreModel

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The memory has these bytes at `a`, below its writable part. -/
structure Holds (m : Memory) (a : Nat) (bytes : List (BitVec 8)) : Prop where
  /-- The address is not null. -/
  some : 0 < a
  /-- The bytes lie in the lower part. -/
  low : a + bytes.length ≤ high
  /-- The contents. -/
  same : ∀ j (h : j < bytes.length), m (BitVec.ofNat 64 (a + j)) = bytes[j]

end BtcLean.Impl.ISA.RV64.Chain.CoreModel
