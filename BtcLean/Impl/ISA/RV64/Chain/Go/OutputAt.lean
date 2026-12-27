import BtcLean.Impl.ISA.RV64.Chain.Go.InputAt
import BtcLean.Transaction.TxOut

/-!
  # A transaction output of btcd in memory

  The structure wire.TxOut has 32 bytes: the value and the public key script.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic

/-- The structure at `a` is this output. -/
structure OutputAt (G : Program) (S : Given) (a : Word) (o : TxOut) : Prop where
  /-- The structure can be read. -/
  shown : Shown G.p.readable 8 (a, 32)
  /-- No function changes it. -/
  own : Within S.I (a, 32)
  /-- The value. -/
  value : readLE S.start a 8 = BitVec.ofNat 64 o.value.toNat
  /-- The public key script. -/
  script : ItemAt G S (a + 8#64) o.scriptPubKey.code.val

end BtcLean.Impl.ISA.RV64.Go
