import BtcLean.Impl.ISA.BlockImages.BtcdDecodeRV64
import BtcLean.Impl.ISA.BlockImages.BtcdMerkleRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Table
import BtcLean.Impl.ISA.RV64.Decode.ReadGlobals

/-!
  # The constants that btcd's decoders read

  The decoders get the reader as an interface value. They allocate objects of a
  few types and print some numbers in their error messages.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.ISA.BlockImages
open Go

/-- The constants are in memory. -/
structure DecodeTables (G : Program) (S : Given) : Prop where
  /-- The methods of `*bytes.Buffer` as an `io.Reader`. -/
  reader : Table G S btcdRV64BufferReaderTableBase btcdRV64BufferReaderTable
  /-- The methods of `*errors.errorString` as an `error`. -/
  errors : Table G S btcdRV64ErrorStringTableBase btcdRV64ErrorStringTable
  /-- The type `*errors.errorString`. -/
  errorType : Table G S btcdRV64ErrorStringTypeBase btcdRV64ErrorStringType
  /-- The type `wire.MessageError`. -/
  messageError : Constant S btcdRV64MessageErrorTypeBase btcdRV64MessageErrorType
  /-- The type `wire.TxIn`. -/
  input : Constant S btcdRV64TxInTypeBase btcdRV64TxInType
  /-- The type `wire.TxOut`. -/
  output : Constant S btcdRV64TxOutTypeBase btcdRV64TxOutType
  /-- The type `wire.MsgTx`. -/
  transaction : Constant S btcdRV64MsgTxTypeBase btcdRV64MsgTxType
  /-- The type `*wire.TxIn`. -/
  inputPointer : Constant S btcdRV64TxInPointerTypeBase btcdRV64TxInPointerType
  /-- The type `*wire.TxOut`. -/
  outputPointer : Constant S btcdRV64TxOutPointerTypeBase btcdRV64TxOutPointerType
  /-- The type `*wire.MsgTx`. -/
  transactionPointer : Constant S btcdRV64MsgTxPointerTypeBase btcdRV64MsgTxPointerType
  /-- The type `[]byte`. -/
  bytes : Constant S btcdRV64BytesTypeBase btcdRV64BytesType
  /-- The type `*[]byte`. -/
  bytesPointer : Constant S btcdRV64BytesPointerTypeBase btcdRV64BytesPointerType
  /-- The type `[1]wire.TxFlag`. -/
  flag : Constant S btcdRV64FlagTypeBase btcdRV64FlagType
  /-- The type `byte`. -/
  byte : Constant S btcdRV64ByteTypeBase btcdRV64ByteType
  /-- The type of the closures that return the buffers. -/
  closure : Constant S btcdRV64ReleaseClosureTypeBase btcdRV64ReleaseClosureType
  /-- The limits in the error messages. -/
  limits : Table G S btcdRV64DecodeLimitsBase btcdRV64DecodeLimits
  /-- The least number behind the marker 254. -/
  limit : Table G S btcdRV64VarIntLimitBase btcdRV64VarIntLimit
  /-- The numbers below 256. -/
  small : Table G S btcdRV64SmallWordsBase btcdRV64SmallWords

end BtcLean.Impl.ISA.RV64.Decode
