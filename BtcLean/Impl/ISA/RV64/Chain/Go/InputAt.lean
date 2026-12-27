import BtcLean.Impl.ISA.RV64.Chain.Go.Rows
import BtcLean.Impl.ISA.RV64.Chain.Go.Text
import BtcLean.Transaction.SegwitInput

/-!
  # A transaction input of btcd in memory

  The structure wire.TxIn has 96 bytes: the previous output with its hash and
  its index, the signature script, the witness and the sequence number.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic

/-- The slice header at `a` has these bytes. -/
def ItemAt (G : Program) (S : Given) (a : Word) (bytes : List UInt8) : Prop :=
  Slice S a bytes.length ∧ Text G S (S.data a) bytes

/-- The structure at `a` is this input with its witness. -/
structure InputAt (G : Program) (S : Given) (a : Word) (i : SegwitInput) : Prop where
  /-- The structure can be read. -/
  shown : Shown G.p.readable 8 (a, 96)
  /-- No function changes it. -/
  own : Within S.I (a, 96)
  /-- The hash of the previous transaction. -/
  hash : Text G S a i.input.prevout.txid.bytes
  /-- The index of the previous output. -/
  index : readLE S.start (a + 32#64) 4 = BitVec.ofNat 64 i.input.prevout.vout.toNat
  /-- The signature script. -/
  script : ItemAt G S (a + 40#64) i.input.scriptSig.code.val
  /-- The number of witness items. -/
  witness : Slice S (a + 64#64) i.witness.val.length
  /-- The witness items. -/
  items : Rows G S 24 (fun a item => ItemAt G S a item.val) (S.data (a + 64#64)) i.witness.val
  /-- The sequence number. -/
  sequence : readLE S.start (a + 88#64) 4 = BitVec.ofNat 64 i.input.sequence.toNat

end BtcLean.Impl.ISA.RV64.Go
