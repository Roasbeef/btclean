import BtcLean.Impl.ISA.Core.LegacyHeader
import BtcLean.Impl.ISA.SerializerWord
import BtcLean.Script.Sighash.Legacy

/-!
  # The first four bytes of Core's legacy signing stream

  The signing routine copies a 32-bit version from the transaction
  into a temporary. The writer must hash that copy in wire order.
  The script code, input index and hash method affect later fields.

  Checked claims:
  * Every ordinary legacy preimage begins with the encoded version.
  * A writer reading the version or a four-byte copy reads that prefix.
-/

namespace BtcLean.Impl.ISA.Core.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Serialize
open BtcLean.Script

variable {m heap : Memory} {src : Word} {body : TxBody}

/-- The first four bytes of the legacy preimage encode the original
transaction version for every script code, index and hash method. -/
theorem version_prefix (code : List UInt8) (body : TxBody) (i : Nat) (method : UInt32) :
    (Sighash.legacyPreimage code body i method).take 4 = Codec.encode body.version := by
  have len : (Codec.encode body.version).length = 4 := by rfl
  simp only [Sighash.legacyPreimage, List.append_assoc]
  exact List.take_left' len

/-- Four bytes copied from the version field give the first writer
argument of the independently serialized preimage. -/
theorem HeaderAt.version_copy (h : HeaderAt m body)
    (copy : readLE heap src 4 = readLE m (transaction + 48) 4)
    (code : List UInt8) (i : Nat) (method : UInt32) :
    ShaReply.argument heap src 4 = (Sighash.legacyPreimage code body i method).take 4 := by
  rw [version_prefix]
  apply SerializerWord.read32
  rw [copy, h.version]
  simp

/-- Reading the transaction's version field directly gives the same
four-byte prefix as serializing it in the signing preimage. -/
theorem HeaderAt.version_prefix (h : HeaderAt m body)
    (code : List UInt8) (i : Nat) (method : UInt32) :
    ShaReply.argument m (transaction + 48) 4 =
      (Sighash.legacyPreimage code body i method).take 4 :=
  h.version_copy rfl code i method

end BtcLean.Impl.ISA.Core.Legacy
