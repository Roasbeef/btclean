import BtcLean.Impl.ISA.BinaryWriterImages
import BtcLean.Impl.ISA.LegacySerializerImages
import BtcLean.Impl.ISA.RV64.WireSpot
import BtcLean.Impl.ISA.TokenizerImages

/-!
  # The code of btcd's legacy serializer on RV64

  The closure of the legacy signature hash runs MsgTx.BtcEncode and
  binary.Write. This module lists the linked routines that they enter.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

/-- The Write method of the digest and the routines that write the fields of a
transaction. -/
def texts : List (Word × Array (BitVec 8)) :=
  [(btcdRV64ShaWriteBase, btcdRV64ShaWrite),
    (btcdRV64WriteVarIntBufBase, btcdRV64WriteVarIntBuf),
    (btcdRV64WriteVarBytesBufBase, btcdRV64WriteVarBytesBuf),
    (btcdRV64WriteOutPointBufBase, btcdRV64WriteOutPointBuf),
    (btcdRV64WriteTxInBufBase, btcdRV64WriteTxInBuf),
    (btcdRV64WriteTxOutBufBase, btcdRV64WriteTxOutBuf),
    (btcdRV64TxEncodeBodyBase, btcdRV64TxEncodeBody)]

/-- The routines without the Write method. -/
def bodies : List (Word × Array (BitVec 8)) := texts.tail

end BtcLean.Impl.ISA.RV64.Wire
