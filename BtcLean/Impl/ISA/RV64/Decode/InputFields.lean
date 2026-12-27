import BtcLean.Impl.ISA.RV64.Chain.Objects.Given
import BtcLean.Transaction.TxIn

/-!
  # An input that btcd has read

  Checked claims: this module only has a definition.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- The structure at `a` is this input. Its script is at `p`. -/
structure InputFields (a : Word) (m : Memory) (p : Word) (x : TxIn) : Prop where
  /-- The hash of the previous transaction. -/
  hash : Symbolic.Bytes m a x.prevout.txid.bytes
  /-- The index of the previous output. -/
  index : readLE m (a + 32#64) 4 = BitVec.ofNat 64 x.prevout.vout.toNat
  /-- The address of the signature script. -/
  ptr : readLE m (a + 40#64) 8 = p
  /-- Its length. -/
  len : readLE m (a + 48#64) 8 = BitVec.ofNat 64 x.scriptSig.code.val.length
  /-- Its capacity. -/
  cap : readLE m (a + 56#64) 8 = BitVec.ofNat 64 x.scriptSig.code.val.length
  /-- The bytes of the signature script. -/
  script : Symbolic.Bytes m p x.scriptSig.code.val
  /-- The sequence number. -/
  sequence : readLE m (a + 88#64) 4 = BitVec.ofNat 64 x.sequence.toNat

end BtcLean.Impl.ISA.RV64.Decode
