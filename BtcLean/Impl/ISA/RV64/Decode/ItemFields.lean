import BtcLean.Impl.ISA.RV64.Chain.Objects.Given
import BtcLean.Serialize.CountedList

/-!
  # A witness item that btcd's decoder has read

  Checked claims: this module only has definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Serialize

/-- The slice at `a` is this witness item. Its bytes are at `p`. -/
structure ItemFields (a : Word) (m : Memory) (p : Word) (x : CountedList UInt8) : Prop where
  /-- The address. -/
  ptr : readLE m a 8 = p
  /-- The length. -/
  len : readLE m (a + 8#64) 8 = BitVec.ofNat 64 x.val.length
  /-- The capacity. -/
  cap : readLE m (a + 16#64) 8 = BitVec.ofNat 64 x.val.length
  /-- The bytes. -/
  bytes : Symbolic.Bytes m p x.val

end BtcLean.Impl.ISA.RV64.Decode
