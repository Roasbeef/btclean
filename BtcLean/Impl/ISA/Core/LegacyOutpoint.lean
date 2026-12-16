import BtcLean.Impl.ISA.Core.LegacyBody
import BtcLean.Impl.ISA.SerializerWord

/-!
  # The wire bytes of a Core input record

  Core stores the outpoint hash at the start of each record. The
  output number and sequence pass through four-byte temporaries.
  Each copy can have a different address and memory from its source.

  Checked claims:
  * The first 32 input bytes are exactly the previous transaction ID.
  * Four-byte copies of the output number and sequence give their
    little-endian wire encodings.
-/

namespace BtcLean.Impl.ISA.Core.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Serialize

variable {m heap : Memory} {p ptr src : Word} {x : TxIn}

/-- The first 32 bytes of a represented input give the transaction ID
in the original outpoint's wire order. -/
theorem InputAt.txid (h : InputAt m p ptr x) :
    ShaReply.argument m p 32 = x.prevout.txid.bytes :=
  ShaReply.reads (by rw [Hash256.bytes, x.prevout.txid.property]; rfl)
    (by rw [Hash256.bytes, x.prevout.txid.property]; decide) h.1

/-- A four-byte copy of the output number gives exactly its wire bytes. -/
theorem InputAt.vout_copy (h : InputAt m p ptr x)
    (copy : readLE heap src 4 = readLE m (p + 32) 4) :
    ShaReply.argument heap src 4 = Codec.encode x.prevout.vout := by
  apply SerializerWord.read32
  rw [copy, h.2.1]
  simp

/-- A four-byte copy of the sequence gives exactly its wire bytes. -/
theorem InputAt.sequence_copy (h : InputAt m p ptr x)
    (copy : readLE heap src 4 = readLE m (p + 72) 4) :
    ShaReply.argument heap src 4 = Codec.encode x.sequence := by
  apply SerializerWord.read32
  rw [copy, h.2.2.1]
  simp

end BtcLean.Impl.ISA.Core.Legacy
