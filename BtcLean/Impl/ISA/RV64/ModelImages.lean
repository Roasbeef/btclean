import BtcLean.Impl.ISA.AmountImages
import BtcLean.Impl.ISA.BlockImages.GoRipemd160RV64
import BtcLean.Impl.ISA.BlockImages.GoSha1RV64
import BtcLean.Impl.ISA.BlockImages.GoSha256RV64
import BtcLean.Impl.ISA.FinalDataImages
import BtcLean.Impl.ISA.GrowImages
import BtcLean.Impl.ISA.InterfaceImages
import BtcLean.Impl.ISA.RV64.GoRipemd160.BlockData
import BtcLean.Impl.ISA.RV64.GoSha1.BlockCode
import BtcLean.Impl.ISA.RV64.GoSha256.BlockData
import BtcLean.Impl.ISA.RV64.LoopImage
import BtcLean.Impl.ISA.RV64.SigHashesEnter
import BtcLean.Impl.ISA.RV64.SpendMemory
import BtcLean.Impl.ISA.RV64.TagTable
import BtcLean.Impl.ISA.SigCacheCallImages
import BtcLean.Impl.ISA.SigCacheImages
import BtcLean.Impl.ISA.Spend.TxInstalled
import BtcLean.Impl.ISA.WireImages

/-!
  # The linked images of one example memory on RV64

  The theorems about btcd's engine and its script loop assume that the linked
  code and constants are loaded. This module puts all of them into one
  address-ordered list. The hash functions are among them, with their tables of
  constants. The write barrier and the FIPS mode are off, and the processor has no
  vector unit. The memory also holds the table of tag hashes that the start of the
  process built.

  Checked claims:
  * The images do not overlap, and they fit below the example transaction.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.BlockImages (btcdRV64Sha256CheckSumBase btcdRV64Sha256CheckSum
  btcdRV64FipsRecordBase btcdRV64FipsRecord btcdRV64FipsGetBase btcdRV64FipsGet
  btcdRV64FipsSetBase btcdRV64FipsSet btcdRV64Sha256ResetJumpBase btcdRV64Sha256ResetJump
  btcdRV64Sha256WriteJumpBase btcdRV64Sha256WriteJump btcdRV64Sha256SumJumpBase
  btcdRV64Sha256SumJump btcdRV64FipsMoveJumpBase btcdRV64FipsMoveJump btcdRV64FipsGrowJumpBase
  btcdRV64FipsGrowJump btcdRV64Sha1WriteBase btcdRV64Sha1Write btcdRV64Sha1CheckSumBase
  btcdRV64Sha1CheckSum btcdRV64SigStandardBase btcdRV64SigStandard btcdRV64Ripemd160WriteBase
  btcdRV64Ripemd160Write btcdRV64Ripemd160SumBase btcdRV64Ripemd160Sum)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.RV64.Execute (vectorFlag)
open BtcLean.Impl.ISA.RV64.Reflect (CodeNumeral)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

/-- The code of the engine, of all opcodes, of the signature cache and of the
runtime functions that they call. -/
def code : List (Word × Array (BitVec 8)) :=
  [(btcdRV64MemEqualBase, btcdRV64MemEqual), (btcdRV64SelectSendBase, btcdRV64SelectSend),
    (btcdRV64SelectRecvBase, btcdRV64SelectRecv), (btcdRV64ConvTBase, btcdRV64ConvT),
    (btcdRV64TypeAssertBase, btcdRV64TypeAssert), (btcdRV64NewObjectBase, btcdRV64NewObject),
    (btcdRV64MoveSliceNoScanBase, btcdRV64MoveSliceNoScan),
    (btcdRV64GrowSliceBufBase, btcdRV64GrowSliceBuf),
    (btcdRV64ConcatString2Base, btcdRV64ConcatString2),
    (btcdRV64ConcatString4Base, btcdRV64ConcatString4),
    (btcdRV64TypedSliceCopyBase, btcdRV64TypedSliceCopy),
    (btcdRV64MakeSliceBase, btcdRV64MakeSlice), (btcdRV64GrowSliceBase, btcdRV64GrowSlice),
    (btcdRV64MemmoveBase, btcdRV64Memmove), (btcdRV64ErrorsAsBase, btcdRV64ErrorsAs),
    (btcdRV64Sha256Base, btcdRV64Sha256), (btcdRV64Sha1SumBase, btcdRV64Sha1Sum),
    (btcdRV64BinaryWriteBase, btcdRV64BinaryWrite), (btcdRV64BinaryFastBase, btcdRV64BinaryFast),
    (btcdRV64BinaryDataSizeBase, btcdRV64BinaryDataSize),
    (btcdRV64PutUint32Base, btcdRV64PutUint32),
    (btcdRV64ConcatString4TrampolineBase, btcdRV64ConcatString4Trampoline),
    (btcdRV64SelectRecvTrampolineBase, btcdRV64SelectRecvTrampoline),
    (btcdRV64SelectSendTrampolineBase, btcdRV64SelectSendTrampoline),
    (btcdRV64MemEqualTrampolineBase, btcdRV64MemEqualTrampoline),
    (btcdRV64NewObjectTrampolineBase, btcdRV64NewObjectTrampoline),
    (btcdRV64ConvTTrampolineBase, btcdRV64ConvTTrampoline),
    (btcdRV64TypeAssertTrampolineBase, btcdRV64TypeAssertTrampoline),
    (btcdRV64Sha256TrampolineBase, btcdRV64Sha256Trampoline),
    (btcdRV64ConcatString2TrampolineBase, btcdRV64ConcatString2Trampoline),
    (btcdRV64ShaResetTrampolineBase, btcdRV64ShaResetTrampoline),
    (btcdRV64GrowSliceTrampolineBase, btcdRV64GrowSliceTrampoline),
    (btcdRV64MemmoveTrampolineBase, btcdRV64MemmoveTrampoline),
    (btcdRV64MakeSliceTrampolineBase, btcdRV64MakeSliceTrampoline),
    (btcdRV64ShaSumTrampolineBase, btcdRV64ShaSumTrampoline),
    (btcdRV64DoubleHashHBase, btcdRV64DoubleHashH),
    (btcdRV64DoubleHashRawBase, btcdRV64DoubleHashRaw),
    (btcdRV64BinaryWriteTrampolineBase, btcdRV64BinaryWriteTrampoline),
    (btcdRV64WriteVarIntBufBase, btcdRV64WriteVarIntBuf),
    (btcdRV64WriteVarBytesBase, btcdRV64WriteVarBytes),
    (btcdRV64WriteVarBytesBufBase, btcdRV64WriteVarBytesBuf),
    (btcdRV64TxEncodeBase, btcdRV64TxEncode), (btcdRV64TxEncodeDeferBase, btcdRV64TxEncodeDefer),
    (btcdRV64TxEncodeBodyBase, btcdRV64TxEncodeBody),
    (btcdRV64WriteOutPointBufBase, btcdRV64WriteOutPointBuf),
    (btcdRV64WriteTxInBufBase, btcdRV64WriteTxInBuf), (btcdRV64WriteTxOutBase, btcdRV64WriteTxOut),
    (btcdRV64WriteTxOutBufBase, btcdRV64WriteTxOutBuf),
    (btcdRV64ECDSASignatureParsesBase, btcdRV64ECDSASignatureParses),
    (btcdRV64ECDSAVerifyBase, btcdRV64ECDSAVerify), (btcdRV64Ripemd160Base, btcdRV64Ripemd160),
    (btcdRV64Hash160Base, btcdRV64Hash160),
    (btcdRV64ECDSAPubKeyParsesBase, btcdRV64ECDSAPubKeyParses),
    (btcdRV64ExecuteOpcodeBase, btcdRV64ExecuteOpcode),
    (btcdRV64VerifyWitnessProgramBase, btcdRV64VerifyWitnessProgram),
    (btcdRV64CheckErrorConditionBase, btcdRV64CheckErrorCondition),
    (btcdRV64EngineStepBase, btcdRV64EngineStep), (btcdRV64ExecuteBase, btcdRV64Execute),
    (btcdRV64ExecuteLoopBase, btcdRV64ExecuteLoop),
    (btcdRV64CheckPubKeyEncodingBase, btcdRV64CheckPubKeyEncoding),
    (btcdRV64CheckSignatureEncodingBase, btcdRV64CheckSignatureEncoding),
    (btcdRV64GetStackBase, btcdRV64GetStack), (btcdRV64SetStackBase, btcdRV64SetStack),
    (btcdRV64BuildWitnessProgramBase, btcdRV64BuildWitnessProgram),
    (btcdRV64NewEngineBase, btcdRV64NewEngine), (btcdRV64PushEncodingBase, btcdRV64PushEncoding),
    (btcdRV64ScriptOpEndBase, btcdRV64ScriptOpEnd),
    (btcdRV64FindAndDeleteBase, btcdRV64FindAndDelete),
    (btcdRV64RemoveSignatureBase, btcdRV64RemoveSignature),
    (btcdRV64FetchInputPrevOutBase, btcdRV64FetchInputPrevOut),
    (btcdRV64PopIfBoolBase, btcdRV64PopIfBool), (btcdRV64OpIfBase, btcdRV64OpIf),
    (btcdRV64OpNotIfBase, btcdRV64OpNotIf), (btcdRV64AbstractVerifyBase, btcdRV64AbstractVerify),
    (btcdRV64OpCheckLockTimeVerifyBase, btcdRV64OpCheckLockTimeVerify),
    (btcdRV64OpCheckSequenceVerifyBase, btcdRV64OpCheckSequenceVerify),
    (btcdRV64OpToAltStackBase, btcdRV64OpToAltStack),
    (btcdRV64OpFromAltStackBase, btcdRV64OpFromAltStack), (btcdRV64OpIfDupBase, btcdRV64OpIfDup),
    (btcdRV64OpPickBase, btcdRV64OpPick), (btcdRV64OpRollBase, btcdRV64OpRoll),
    (btcdRV64OpSizeBase, btcdRV64OpSize), (btcdRV64OpcodeEqualBase, btcdRV64OpcodeEqual),
    (btcdRV64OpcodeEqualVerifyBase, btcdRV64OpcodeEqualVerify),
    (btcdRV64Op1AddBase, btcdRV64Op1Add), (btcdRV64Op1SubBase, btcdRV64Op1Sub),
    (btcdRV64OpNegateBase, btcdRV64OpNegate), (btcdRV64OpAbsBase, btcdRV64OpAbs),
    (btcdRV64OpNotBase, btcdRV64OpNot), (btcdRV64Op0NotEqualBase, btcdRV64Op0NotEqual),
    (btcdRV64OpAddBase, btcdRV64OpAdd), (btcdRV64OpSubBase, btcdRV64OpSub),
    (btcdRV64OpBoolAndBase, btcdRV64OpBoolAnd), (btcdRV64OpBoolOrBase, btcdRV64OpBoolOr),
    (btcdRV64OpNumEqualBase, btcdRV64OpNumEqual),
    (btcdRV64OpNumEqualVerifyBase, btcdRV64OpNumEqualVerify),
    (btcdRV64OpNumNotEqualBase, btcdRV64OpNumNotEqual),
    (btcdRV64OpLessThanBase, btcdRV64OpLessThan),
    (btcdRV64OpGreaterThanBase, btcdRV64OpGreaterThan),
    (btcdRV64OpLessThanOrEqualBase, btcdRV64OpLessThanOrEqual),
    (btcdRV64OpGreaterThanOrEqualBase, btcdRV64OpGreaterThanOrEqual),
    (btcdRV64OpMinBase, btcdRV64OpMin), (btcdRV64OpMaxBase, btcdRV64OpMax),
    (btcdRV64OpWithinBase, btcdRV64OpWithin), (btcdRV64OpRipemd160Base, btcdRV64OpRipemd160),
    (btcdRV64OpSha1Base, btcdRV64OpSha1),
    (btcdRV64Sha1SumTrampolineBase, btcdRV64Sha1SumTrampoline),
    (btcdRV64OpSha256Base, btcdRV64OpSha256), (btcdRV64OpcodeHash160Base, btcdRV64OpcodeHash160),
    (btcdRV64OpHash256Base, btcdRV64OpHash256),
    (btcdRV64OpcodeCheckSigBase, btcdRV64OpcodeCheckSig),
    (btcdRV64ErrorsAsTrampolineBase, btcdRV64ErrorsAsTrampoline),
    (btcdRV64OpCheckSigVerifyBase, btcdRV64OpCheckSigVerify),
    (btcdRV64OpcodeCheckSigAddBase, btcdRV64OpcodeCheckSigAdd),
    (btcdRV64OpCheckMultiSigBase, btcdRV64OpCheckMultiSig),
    (btcdRV64OpCheckMultiSigVerifyBase, btcdRV64OpCheckMultiSigVerify),
    (btcdRV64DispatchOpcodeBase, btcdRV64DispatchOpcode),
    (btcdRV64IsWitnessProgramBase, btcdRV64IsWitnessProgram),
    (btcdRV64ExtractWitnessProgramInfoBase, btcdRV64ExtractWitnessProgramInfo),
    (btcdRV64PushOnlyBase, btcdRV64PushOnly),
    (btcdRV64RemoveOpcodeRawBase, btcdRV64RemoveOpcodeRaw),
    (btcdRV64CheckScriptParsesBase, btcdRV64CheckScriptParses),
    (btcdRV64MakeScriptNumBase, btcdRV64MakeScriptNum),
    (btcdRV64ShallowCopyTxBase, btcdRV64ShallowCopyTx),
    (btcdRV64CalcSignatureHashBase, btcdRV64CalcSignatureHash),
    (btcdRV64CalcSignatureHashFuncBase, btcdRV64CalcSignatureHashFunc),
    (btcdRV64WitnessSignatureHashBase, btcdRV64WitnessSignatureHash),
    (btcdRV64WitnessSignatureHashFuncBase, btcdRV64WitnessSignatureHashFunc),
    (btcdRV64WitnessSingleOutputFuncBase, btcdRV64WitnessSingleOutputFunc),
    (btcdRV64SigVerifierVerifyBase, btcdRV64SigVerifierVerify),
    (btcdRV64ParseBaseSigAndPubkeyBase, btcdRV64ParseBaseSigAndPubkey),
    (btcdRV64ParseBaseSigVerifierBase, btcdRV64ParseBaseSigVerifier),
    (btcdRV64NewBaseSigVerifierBase, btcdRV64NewBaseSigVerifier),
    (btcdRV64VerifySigCheckBase, btcdRV64VerifySigCheck),
    (btcdRV64CheckSignatureBase, btcdRV64CheckSignature),
    (btcdRV64BaseSigVerifierVerifyBase, btcdRV64BaseSigVerifierVerify),
    (btcdRV64NewBaseSegwitSigVerifierBase, btcdRV64NewBaseSegwitSigVerifier),
    (btcdRV64VerifySegwitV0Base, btcdRV64VerifySegwitV0), (btcdRV64PushIntBase, btcdRV64PushInt),
    (btcdRV64StackPopIntBase, btcdRV64StackPopInt), (btcdRV64PopBoolBase, btcdRV64PopBool),
    (btcdRV64NipNBase, btcdRV64NipN),
    (btcdRV64TypedSliceCopyTrampolineBase, btcdRV64TypedSliceCopyTrampoline),
    (btcdRV64TuckBase, btcdRV64Tuck), (btcdRV64DropNBase, btcdRV64DropN),
    (btcdRV64DupNBase, btcdRV64DupN), (btcdRV64RotNBase, btcdRV64RotN),
    (btcdRV64SwapNBase, btcdRV64SwapN), (btcdRV64OverNBase, btcdRV64OverN),
    (btcdRV64RollNBase, btcdRV64RollN),
    (btcdRV64PayToPubKeyHashScriptBase, btcdRV64PayToPubKeyHashScript),
    (btcdRV64GrowSliceBufTrampolineBase, btcdRV64GrowSliceBufTrampoline),
    (btcdRV64MoveSliceNoScanTrampolineBase, btcdRV64MoveSliceNoScanTrampoline),
    (btcdRV64NextBase, btcdRV64Next),
    (btcdRV64ConcatString4TrampolineBase, btcdRV64ConcatString4Trampoline),
    (btcdRV64ShaResetBase, btcdRV64ShaReset), (btcdRV64ShaWriteBase, btcdRV64ShaWrite),
    (btcdRV64ShaSumBase, btcdRV64ShaSum),
    (btcdRV64CanonicalDataPushBase, btcdRV64CanonicalDataPush),
    (btcdRV64FinalOpcodeDataBase, btcdRV64FinalOpcodeData),
    (btcdRV64NewTaprootSigVerifierBase, btcdRV64NewTaprootSigVerifier),
    (btcdRV64ParseTaprootSigAndPubKeyBase, btcdRV64ParseTaprootSigAndPubKey),
    (btcdRV64TaprootSigVerifierVerifyBase, btcdRV64TaprootSigVerifierVerify),
    (btcdRV64TaprootSignatureHashBase, btcdRV64TaprootSignatureHash),
    (btcdRV64KeyPathWithAnnexBase, btcdRV64KeyPathWithAnnex),
    (btcdRV64WriteDigestExtensionsBase, btcdRV64WriteDigestExtensions),
    (btcdRV64BufferWriteByteTrampolineBase, btcdRV64BufferWriteByteTrampoline),
    (btcdRV64BufferWriteByteBase, btcdRV64BufferWriteByte),
    (btcdRV64BufferWriteTrampolineBase, btcdRV64BufferWriteTrampoline),
    (btcdRV64BufferWriteBase, btcdRV64BufferWrite),
    (btcdRV64BufferBytesTrampolineBase, btcdRV64BufferBytesTrampoline),
    (btcdRV64BufferBytesBase, btcdRV64BufferBytes),
    (btcdRV64WriteOutPointBase, btcdRV64WriteOutPoint),
    (btcdRV64TaggedHashBase, btcdRV64TaggedHash), (btcdRV64HashBBase, btcdRV64HashB),
    (btcdRV64SchnorrParsePubKeyBase, btcdRV64SchnorrParsePubKey),
    (btcdRV64SchnorrSignatureParseBase, btcdRV64SchnorrSignatureParse),
    (btcdRV64SchnorrVerifyBase, btcdRV64SchnorrVerify),
    (btcdRV64ScriptPathWithAnnexBase, btcdRV64ScriptPathWithAnnex),
    (btcdRV64ScriptPathWithVersionBase, btcdRV64ScriptPathWithVersion),
    (btcdRV64NewBaseTapscriptSigVerifierBase, btcdRV64NewBaseTapscriptSigVerifier),
    (btcdRV64VerifyTapscriptBase, btcdRV64VerifyTapscript),
    (btcdRV64ParseControlBlockFieldsBase, btcdRV64ParseControlBlockFields),
    (btcdRV64VerifyTaprootLeafCommitmentBase, btcdRV64VerifyTaprootLeafCommitment),
    (btcdRV64TapscriptRootHashBase, btcdRV64TapscriptRootHash),
    (btcdRV64TapLeafHashBase, btcdRV64TapLeafHash),
    (btcdRV64TapBranchHashBase, btcdRV64TapBranchHash),
    (btcdRV64TapTweakHashBase, btcdRV64TapTweakHash),
    (btcdRV64TaprootOutputKeyBase, btcdRV64TaprootOutputKey),
    (btcdRV64TaprootOutputKeyFromTweakBase, btcdRV64TaprootOutputKeyFromTweak),
    (btcdRV64BytesCompareTrampolineBase, btcdRV64BytesCompareTrampoline),
    (btcdRV64BytesCompareBase, btcdRV64BytesCompare),
    (btcdRV64InterfaceEqualTrampolineBase, btcdRV64InterfaceEqualTrampoline),
    (btcdRV64InterfaceEqualBase, btcdRV64InterfaceEqual), (btcdRV64ScanBase, btcdRV64Scan),
    (btcdRV64VerifyTaprootKeySpendBase, btcdRV64VerifyTaprootKeySpend),
    (btcdRV64FetchPrevOutsBase, btcdRV64FetchPrevOuts),
    (btcdRV64NewTxSigHashesBodyBase, btcdRV64NewTxSigHashesBody),
    (btcdRV64HashOutputsBase, btcdRV64HashOutputs),
    (btcdRV64HashPrevOutsBase, btcdRV64HashPrevOuts),
    (btcdRV64HashSequenceBase, btcdRV64HashSequence),
    (btcdRV64HashInputAmountsBase, btcdRV64HashInputAmounts),
    (btcdRV64HashInputScriptsBase, btcdRV64HashInputScripts),
    (btcdRV64BufferGrowBase, btcdRV64BufferGrow),
    (btcdRV64BufferGrowSliceBase, btcdRV64BufferGrowSlice),
    (btcdRV64BufferGrowSliceDeferBase, btcdRV64BufferGrowSliceDefer),
    (btcdRV64MemClearBase, btcdRV64MemClear),
    (btcdRV64GoRecoverBase, btcdRV64GoRecover),
    (btcdRV64WriteVarBytesDeferBase, btcdRV64WriteVarBytesDefer),
    (btcdRV64WriteTxOutDeferBase, btcdRV64WriteTxOutDefer),
    (btcdRV64WriteOutPointDeferBase, btcdRV64WriteOutPointDefer),
    (btcdRV64PutUint64Base, btcdRV64PutUint64),
    (btcdRV64HashSetBytesBase, btcdRV64HashSetBytes),
    (btcdRV64MapAccess2FastStrBase, btcdRV64MapAccess2FastStr),
    (btcdRV64MapAccess2FastStrTrampolineBase, btcdRV64MapAccess2FastStrTrampoline),
    (btcdRV64ShaWriteTrampolineBase, btcdRV64ShaWriteTrampoline),
    (btcdRV64SigCacheCheckBase, btcdRV64SigCacheCheck),
    (btcdRV64SigCacheExistsBase, btcdRV64SigCacheExists),
    (btcdRV64SigCacheAddBase, btcdRV64SigCacheAdd),
    (btcdRV64SigCacheAddDeferBase, btcdRV64SigCacheAddDefer),
    (btcdRV64SemacquireReadTrampolineBase, btcdRV64SemacquireReadTrampoline),
    (btcdRV64SemacquireReadBase, btcdRV64SemacquireRead),
    (btcdRV64ReadUnlockSlowTrampolineBase, btcdRV64ReadUnlockSlowTrampoline),
    (btcdRV64ReadUnlockSlowBase, btcdRV64ReadUnlockSlow),
    (btcdRV64MapAccess2TrampolineBase, btcdRV64MapAccess2Trampoline),
    (btcdRV64MapAccess2Base, btcdRV64MapAccess2),
    (btcdRV64RWMutexLockTrampolineBase, btcdRV64RWMutexLockTrampoline),
    (btcdRV64RWMutexLockBase, btcdRV64RWMutexLock),
    (btcdRV64RWMutexUnlockTrampolineBase, btcdRV64RWMutexUnlockTrampoline),
    (btcdRV64RWMutexUnlockBase, btcdRV64RWMutexUnlock),
    (btcdRV64MapIterStartTrampolineBase, btcdRV64MapIterStartTrampoline),
    (btcdRV64MapIterStartBase, btcdRV64MapIterStart),
    (btcdRV64MapDeleteTrampolineBase, btcdRV64MapDeleteTrampoline),
    (btcdRV64MapDeleteBase, btcdRV64MapDelete),
    (btcdRV64MapAssignTrampolineBase, btcdRV64MapAssignTrampoline),
    (btcdRV64MapAssignBase, btcdRV64MapAssign),
    (btcdRV64BarrierMoveTrampolineBase, btcdRV64BarrierMoveTrampoline),
    (btcdRV64BarrierMoveBase, btcdRV64BarrierMove),
    (btcdRV64Sha256CheckSumBase, btcdRV64Sha256CheckSum),
    (btcdRV64FipsRecordBase, btcdRV64FipsRecord),
    (btcdRV64FipsGetBase, btcdRV64FipsGet),
    (btcdRV64FipsSetBase, btcdRV64FipsSet),
    (btcdRV64Sha256ResetJumpBase, btcdRV64Sha256ResetJump),
    (btcdRV64Sha256WriteJumpBase, btcdRV64Sha256WriteJump),
    (btcdRV64Sha256SumJumpBase, btcdRV64Sha256SumJump),
    (btcdRV64FipsMoveJumpBase, btcdRV64FipsMoveJump),
    (btcdRV64FipsGrowJumpBase, btcdRV64FipsGrowJump),
    (btcdRV64Sha1WriteBase, btcdRV64Sha1Write),
    (btcdRV64Sha1CheckSumBase, btcdRV64Sha1CheckSum),
    (btcdRV64SigStandardBase, btcdRV64SigStandard),
    (btcdRV64Ripemd160WriteBase, btcdRV64Ripemd160Write),
    (btcdRV64Ripemd160SumBase, btcdRV64Ripemd160Sum)]

/-- The type descriptors and the other constants. -/
def data : List (Word × Array (BitVec 8)) :=
  [(btcdRV64ParsedSigPointerTypeBase, btcdRV64ParsedSigPointerType),
    (btcdRV64ByteSliceTypeBase, btcdRV64ByteSliceType), (btcdRV64ByteTypeBase, btcdRV64ByteType),
    (btcdRV64Uint32TypeBase, btcdRV64Uint32Type), (btcdRV64IntTypeBase, btcdRV64IntType),
    (btcdRV64Bytes32TypeBase, btcdRV64Bytes32Type), (btcdRV64DigestTypeBase, btcdRV64DigestType),
    (btcdRV64Bytes3TypeBase, btcdRV64Bytes3Type), (btcdRV64Bytes4TypeBase, btcdRV64Bytes4Type),
    (btcdRV64Bytes8TypeBase, btcdRV64Bytes8Type), (btcdRV64TrueTypeBase, btcdRV64TrueType),
    (btcdRV64ScriptPairTypeBase, btcdRV64ScriptPairType),
    (btcdRV64TxInPointerTypeBase, btcdRV64TxInPointerType),
    (btcdRV64TxOutPointerTypeBase, btcdRV64TxOutPointerType),
    (btcdRV64ScriptErrorPointerTypeBase, btcdRV64ScriptErrorPointerType),
    (btcdRV64SingleTypeBase, btcdRV64SingleType),
    (btcdRV64AnnexClosureTypeBase, btcdRV64AnnexClosureType),
    (btcdRV64TxOutTypeBase, btcdRV64TxOutType),
    (btcdRV64VersionClosureTypeBase, btcdRV64VersionClosureType),
    (btcdRV64ScriptErrorTypeBase, btcdRV64ScriptErrorType),
    (btcdRV64ParsedSigTypeBase, btcdRV64ParsedSigType),
    (btcdRV64BufferTypeBase, btcdRV64BufferType), (btcdRV64TxInTypeBase, btcdRV64TxInType),
    (btcdRV64TaprootOptionsTypeBase, btcdRV64TaprootOptionsType),
    (btcdRV64TaprootContextTypeBase, btcdRV64TaprootContextType),
    (btcdRV64ShaDigestTypeBase, btcdRV64ShaDigestType),
    (btcdRV64TaprootVerifierTypeBase, btcdRV64TaprootVerifierType),
    (btcdRV64EngineTypeBase, btcdRV64EngineType), (btcdRV64ErrorITabBase, btcdRV64ErrorITab),
    (btcdRV64HashITabBase, btcdRV64HashITab),
    (btcdRV64LittleEndianITabBase, btcdRV64LittleEndianITab),
    (btcdRV64SuccessBase, btcdRV64Success), (btcdRV64ErrECDSAParseBase, btcdRV64ErrECDSAParse),
    (btcdRV64WriterITabBase, btcdRV64WriterITab), (btcdRV64Int32TypeBase, btcdRV64Int32Type),
    (btcdRV64TapSighashTagBase, btcdRV64TapSighashTag),
    (btcdRV64TapSighashTextBase, btcdRV64TapSighashText),
    (btcdRV64ErrSighashTypeBase, btcdRV64ErrSighashType),
    (btcdRV64ErrSighashSingleBase, btcdRV64ErrSighashSingle),
    (btcdRV64ErrTweakRangeBase, btcdRV64ErrTweakRange),
    (btcdRV64ErrTweakInfinityBase, btcdRV64ErrTweakInfinity),
    (btcdRV64TapLeafTagBase, btcdRV64TapLeafTag), (btcdRV64TapLeafTextBase, btcdRV64TapLeafText),
    (btcdRV64TapBranchTagBase, btcdRV64TapBranchTag),
    (btcdRV64TapBranchTextBase, btcdRV64TapBranchText),
    (btcdRV64TapTweakTagBase, btcdRV64TapTweakTag),
    (btcdRV64TapTweakTextBase, btcdRV64TapTweakText), SigHashes.hashesType,
    (btcdRV64Int64TypeBase, btcdRV64Int64Type),
    (btcdRV64BinaryLowHashBase, btcdRV64BinaryLowHash),
    (btcdRV64BinaryHighHashBase, btcdRV64BinaryHighHash),
    (btcdRV64TagMapTypeBase, btcdRV64TagMapType),
    (btcdRV64ErrorStringITabBase, btcdRV64ErrorStringITab),
    (btcdRV64ErrorStringPointerTypeBase, btcdRV64ErrorStringPointerType),
    (Runtime.tagTable, Runtime.tagHeader), (Runtime.tagGroup, Runtime.tagEntries)]

/-- The address of the goroutine. Its stack bound is the last word below the stack. -/
def thread : Word := 0x7fffffffffffe8

/-- The address of the counter of the allocator. -/
def counter : Word := 0xfe0000

/-- The code of a block function. -/
def numeral (c : CodeNumeral) : Segment := ⟨BitVec.ofNat 64 c.base, c.size, fun j => c.bytes[j]!⟩

/-- The 64 round constants of SHA-256. -/
def rounds : Segment :=
  ⟨GoSha256.constants.1, 256, fun j =>
    (BtcLean.Sha256.roundConstants[j / 4]!.toBitVec >>> (8 * (j % 4))).truncate 8⟩

/-- The four tables of RIPEMD-160. -/
def orders : Segment :=
  ⟨GoRipemd160.tables.1, 2560, fun j =>
    (BitVec.ofNat 64 (Reflect.nth 0 (j / 8) GoRipemd160.tableEntries) >>> (8 * (j % 8))).truncate 8⟩

/-- The words and tables that the linker or the program start fills in, and the three
block functions. The allocator has given away nothing. -/
def fields : List Segment :=
  [.field counter 0, .table btcdRV64OpcodesBase btcdRV64Opcodes,
    .field btcdRV64Slot btcdRV64OpcodesBase, .field btcdRV64BinarySerializer 0,
    .field btcdRV64Barrier 0, .image vectorFlag #[0],
    .field btcdRV64PrecomputedTags Runtime.tagTable, numeral GoSha256.blockCode,
    numeral GoSha1.blockCode, numeral GoRipemd160.blockCode, rounds, orders, .image 0xa9b7d3 #[0]]

/-- One linked symbol. -/
def symbol (t : Word × Array (BitVec 8)) : Segment := .image t.1 t.2

/-- All segments in the order of their addresses. -/
def segments : List Segment :=
  List.insertionSort (fun a b => a.start.toNat ≤ b.start.toNat)
    ((code ++ data).map symbol ++ fields)

/-- The images lie between the scripts and the table of inputs. -/
theorem fits : Segment.ordered 0xf000 (segments ++ [.field 0x1000000 0x4000]) = true := by
  decide +kernel

/-- Every symbol is in the list. -/
theorem symbol_mem {t : Word × Array (BitVec 8)} (mem : t ∈ code ++ data) :
    symbol t ∈ segments := by
  rw [segments, List.mem_insertionSort, List.mem_append]
  exact .inl (List.mem_map_of_mem mem)

/-- Every filled word is in the list. -/
theorem field_mem {s : Segment} (mem : s ∈ fields) : s ∈ segments := by
  rw [segments, List.mem_insertionSort, List.mem_append]
  exact .inr mem

/-- The code lies in the text section, at even addresses. -/
theorem code_low : ∀ t ∈ code, t.1.toNat % 2 = 0 ∧ 0x10000 ≤ t.1.toNat ∧
    t.1.toNat + t.2.size ≤ 0x400000 := by
  have all : code.all (fun t => decide (t.1.toNat % 2 = 0 ∧ 0x10000 ≤ t.1.toNat ∧
      t.1.toNat + t.2.size ≤ 0x400000)) = true := by decide +kernel
  exact fun t mem => of_decide_eq_true (List.all_eq_true.mp all t mem)

end BtcLean.Impl.ISA.RV64.Model
