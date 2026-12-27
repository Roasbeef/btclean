import BtcLean.Impl.ISA.BlockRules.Sizes
import BtcLean.Impl.ISA.RV64.Chain.Go.OutputAt

/-!
  # A transaction of btcd in memory

  The structure wire.MsgTx has 64 bytes: the version, the slices of pointers
  to the inputs and to the outputs and the lock time.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BlockRules

/-- The structure at `a` is this transaction. -/
structure TxAt (G : Program) (S : Given) (a : Word) (tx : Tx) : Prop where
  /-- The structure can be read. -/
  shown : Shown G.p.readable 8 (a, 64)
  /-- No function changes it. -/
  own : Within S.I (a, 64)
  /-- The version. -/
  version : readLE S.start a 4 = BitVec.ofNat 64 tx.body.version.toNat
  /-- The number of inputs. -/
  ins : Slice S (a + 8#64) (slots tx).length
  /-- The inputs with their witnesses. -/
  inputs : Pointers G S (InputAt G S) (S.data (a + 8#64)) (slots tx)
  /-- The number of outputs. -/
  outs : Slice S (a + 32#64) tx.body.outputs.val.length
  /-- The outputs. -/
  outputs : Pointers G S (OutputAt G S) (S.data (a + 32#64)) tx.body.outputs.val
  /-- The lock time. -/
  lockTime : readLE S.start (a + 56#64) 4 = BitVec.ofNat 64 tx.body.lockTime.toNat

end BtcLean.Impl.ISA.RV64.Go
