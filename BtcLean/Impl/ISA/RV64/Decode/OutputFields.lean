import BtcLean.Impl.ISA.RV64.Chain.Objects.Given
import BtcLean.Transaction.TxOut

/-!
  # An output that btcd has read

  Checked claims: this module only has a definition.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- The structure at `a` is this output. Its script is at `p`. -/
structure OutputFields (a : Word) (m : Memory) (p : Word) (x : TxOut) : Prop where
  /-- The value. -/
  value : readLE m a 8 = BitVec.ofNat 64 x.value.toNat
  /-- The address of the public key script. -/
  ptr : readLE m (a + 8#64) 8 = p
  /-- Its length. -/
  len : readLE m (a + 16#64) 8 = BitVec.ofNat 64 x.scriptPubKey.code.val.length
  /-- Its capacity. -/
  cap : readLE m (a + 24#64) 8 = BitVec.ofNat 64 x.scriptPubKey.code.val.length
  /-- The bytes of the public key script. -/
  script : Symbolic.Bytes m p x.scriptPubKey.code.val

end BtcLean.Impl.ISA.RV64.Decode
