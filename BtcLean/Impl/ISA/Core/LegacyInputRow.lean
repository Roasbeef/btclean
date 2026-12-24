import BtcLean.Impl.ISA.StackBlock
import BtcLean.Impl.ISA.ShaReply
import BtcLean.Transaction.TxBody

/-!
  # One input record of the caller's transaction

  The legacy serializer reads the outpoint and the sequence of an input.
  It does not read the unlocking script.

  Checked claims:
  * The record survives every write in the stack block.
-/

namespace BtcLean.Impl.ISA.Core.Legacy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.StackBlock

variable {ok : Word → Prop} {z : Word × Nat} {sp row : Word} {m heap : Memory} {x : TxIn}
  {os : List (Word × Nat)}

/-- The fields of one 104-byte input record that a signature hash reads. -/
structure InputRow (ok : Word → Prop) (z : Word × Nat) (sp : Word) (m : Memory) (row : Word)
    (x : TxIn) : Prop where
  /-- The record is a caller range. -/
  record : Foreign ok z sp row 76
  /-- The outpoint hash is at the start. -/
  txid : ShaReply.argument m row 32#64 = x.prevout.txid.bytes
  /-- The output number follows it. -/
  vout : (readLE m (row + 32#64) 4).truncate 32 = x.prevout.vout.toBitVec
  /-- The sequence is at offset 72. -/
  sequence : (readLE m (row + 72#64) 4).truncate 32 = x.sequence.toBitVec

/-- The record survives every write in the block. -/
theorem InputRow.after (h : InputRow ok z sp m row x) (keep : Changes (spots sp os) m heap)
    (fit : Within z os) : InputRow ok z sp heap row x := by
  refine ⟨h.record, ?_, ?_, ?_⟩
  · exact (keep.argument ((h.record.head 32 (by decide)).2.clear fit)).trans h.txid
  · exact (h.record.field 32 4 (by decide)).keep keep fit ▸ h.vout
  · exact (h.record.field 72 4 (by decide)).keep keep fit ▸ h.sequence

end BtcLean.Impl.ISA.Core.Legacy
