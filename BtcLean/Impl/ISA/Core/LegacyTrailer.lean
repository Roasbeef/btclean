import BtcLean.Impl.ISA.Core.LegacyHeader
import BtcLean.Impl.ISA.Core.LegacyOutputStream
import BtcLean.Impl.ISA.SerializerWord

/-!
  # The final two fields of a legacy SIGHASH_ALL stream

  The lock time belongs to the selected transaction. The method
  belongs to the signature. The two arguments can come from separate
  memories because the first Write can reuse the second call's scratch.

  Checked claims:
  * Reading a four-byte copy of the lock time yields the original wire field.
  * Reading the full method yields all four bytes of its encoding.
  * In order these two arguments complete the ordinary method-one preimage.
-/

namespace BtcLean.Impl.ISA.Core.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Serialize
open BtcLean.Impl.ISA.Spend

variable {m heap : Memory} {src : Word} {body : TxBody}

/-- A four-byte copy of the original transaction's lock time yields
its wire encoding when read by the SHA writer. -/
theorem HeaderAt.lockTime_copy (h : HeaderAt m body)
    (copy : readLE heap src 4 = readLE m (transaction + 52) 4) :
    ShaReply.argument heap src 4 = Codec.encode body.lockTime := by
  apply SerializerWord.read32
  rw [copy, h.lockTime]
  simp

/-- A four-byte method word supplies its entire little-endian encoding. -/
theorem method_copy {method : UInt32}
    (copy : readLE heap src 4 = method.toBitVec.zeroExtend 64) :
    ShaReply.argument heap src 4 = Codec.encode method := by
  apply SerializerWord.read32
  rw [copy]
  simp

/-- Appending the two measured arguments in call order to the full
output stream gives the selected method-one preimage. -/
theorem HeaderAt.finish {i : Nat} {hash sig : List UInt8} {other : Memory} {ptr : Word}
    (h : HeaderAt m body) (valid : i < body.inputs.val.length) (size : hash.length = 20)
    (lock : readLE heap src 4 = readLE m (transaction + 52) 4)
    (method : readLE other ptr 4 = 1) :
    let b := LegacySigning.modified body i (LegacyInputs.keyHashScript hash sig size) 1
    SerializerOutputs.bytes b body.outputs.val.length ++ ShaReply.argument heap src 4 ++
      ShaReply.argument other ptr 4 =
        Script.Sighash.legacyPreimage (Spend.keyHashCode hash sig) body i 1 := by
  intro b
  rw [h.lockTime_copy lock, method_copy (method := 1) method]
  exact outputs_complete valid size

end BtcLean.Impl.ISA.Core.Legacy
