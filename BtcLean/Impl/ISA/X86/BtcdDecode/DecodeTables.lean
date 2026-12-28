import BtcLean.Impl.ISA.BlockImages.BtcdDecodeAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdMerkleAMD64
import BtcLean.Impl.ISA.RV64.Chain.Go.Table
import BtcLean.Impl.ISA.X86.Chain.Go.Program

/-!
  # The constants that btcd's x86-64 decoders read

  The decoders get the reader as an interface value. They allocate objects of a
  few types and print some numbers in their error messages.

  Checked claims: this module only has a definition.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Go (Given Table Constant)
open BtcLean.Impl.ISA.X86.Go

/-- The constants are in memory. -/
structure DecodeTables (G : Program) (S : Given) : Prop where
  /-- The methods of `*bytes.Buffer` as an `io.Reader`. -/
  reader : Table G.base S btcdAMD64BufferReaderTableBase btcdAMD64BufferReaderTable
  /-- The methods of `*errors.errorString` as an `error`. -/
  errors : Table G.base S btcdAMD64ErrorStringTableBase btcdAMD64ErrorStringTable
  /-- The type `*errors.errorString`. -/
  errorType : Table G.base S btcdAMD64ErrorStringTypeBase btcdAMD64ErrorStringType
  /-- The type `wire.MessageError`. -/
  messageError : Constant S btcdAMD64MessageErrorTypeBase btcdAMD64MessageErrorType
  /-- The type `wire.TxIn`. -/
  input : Constant S btcdAMD64TxInTypeBase btcdAMD64TxInType
  /-- The type `wire.TxOut`. -/
  output : Constant S btcdAMD64TxOutTypeBase btcdAMD64TxOutType
  /-- The type `wire.MsgTx`. -/
  transaction : Constant S btcdAMD64MsgTxTypeBase btcdAMD64MsgTxType
  /-- The type `*wire.TxIn`. -/
  inputPointer : Constant S btcdAMD64TxInPointerTypeBase btcdAMD64TxInPointerType
  /-- The type `*wire.TxOut`. -/
  outputPointer : Constant S btcdAMD64TxOutPointerTypeBase btcdAMD64TxOutPointerType
  /-- The type `*wire.MsgTx`. -/
  transactionPointer : Constant S btcdAMD64MsgTxPointerTypeBase btcdAMD64MsgTxPointerType
  /-- The type `[]byte`. -/
  bytes : Constant S btcdAMD64BytesTypeBase btcdAMD64BytesType
  /-- The type `*[]byte`. -/
  bytesPointer : Constant S btcdAMD64BytesPointerTypeBase btcdAMD64BytesPointerType
  /-- The type `[1]wire.TxFlag`. -/
  flag : Constant S btcdAMD64FlagTypeBase btcdAMD64FlagType
  /-- The type `byte`. -/
  byte : Constant S btcdAMD64ByteTypeBase btcdAMD64ByteType
  /-- The type of the closures that return the buffers. -/
  closure : Constant S btcdAMD64ReleaseClosureTypeBase btcdAMD64ReleaseClosureType
  /-- The limits in the error messages. -/
  limits : Table G.base S btcdAMD64DecodeLimitsBase btcdAMD64DecodeLimits
  /-- The least number behind the marker 254. -/
  limit : Table G.base S btcdAMD64VarIntLimitBase btcdAMD64VarIntLimit
  /-- The numbers below 256. -/
  small : Table G.base S btcdAMD64SmallWordsBase btcdAMD64SmallWords

end BtcLean.Impl.ISA.X86.BtcdDecode
