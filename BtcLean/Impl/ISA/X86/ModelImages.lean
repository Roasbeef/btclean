import BtcLean.Impl.ISA.AmountImages
import BtcLean.Impl.ISA.BlockImages.GoRipemd160AMD64
import BtcLean.Impl.ISA.BlockImages.GoSha1AMD64
import BtcLean.Impl.ISA.BlockImages.GoSha256AMD64
import BtcLean.Impl.ISA.ConditionalImages
import BtcLean.Impl.ISA.FinalDataImages
import BtcLean.Impl.ISA.GrowImages
import BtcLean.Impl.ISA.HandlerImages
import BtcLean.Impl.ISA.InterfaceImages
import BtcLean.Impl.ISA.LegacySerializerImages
import BtcLean.Impl.ISA.MultisigImages
import BtcLean.Impl.ISA.ProgramImages
import BtcLean.Impl.ISA.PushOnlyImages
import BtcLean.Impl.ISA.SavedStackImages
import BtcLean.Impl.ISA.SegwitImages
import BtcLean.Impl.ISA.SigAddImages
import BtcLean.Impl.ISA.SigCacheCallImages
import BtcLean.Impl.ISA.SigCacheImages
import BtcLean.Impl.ISA.SigHashesImages
import BtcLean.Impl.ISA.StackImages
import BtcLean.Impl.ISA.StackOpcodeImages
import BtcLean.Impl.ISA.TaprootImages
import BtcLean.Impl.ISA.WireImages
import BtcLean.Impl.ISA.X86.EngineResult
import BtcLean.Impl.ISA.X86.GoRipemd160.BlockData
import BtcLean.Impl.ISA.X86.GoSha1.BlockCode
import BtcLean.Impl.ISA.X86.GoSha256.BlockData
import BtcLean.Impl.ISA.X86.ModelTags
import BtcLean.Impl.ISA.X86.OpCheckSigImage
import BtcLean.Impl.ISA.Spend.TxInstalled

/-!
  # The linked images of one example memory on x86-64

  The theorems about btcd's opcodes and its engine assume that the linked code
  and constants are loaded. This module puts all of them into one address-ordered list. The
  write barrier is off, and the counter of the allocator is zero. The word below the thread base
  has the address of the goroutine. The table of tag hashes has one entry. The hash functions use
  their generic code, so the processor has neither AVX2 nor the SHA instructions, and the FIPS
  mode is off.

  Checked claims:
  * The images do not overlap, and they fit below the example transaction.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.BlockImages (btcdAMD64Sha256CheckSumBase btcdAMD64Sha256CheckSum
  btcdAMD64Sha256BlockBase btcdAMD64Sha256Block btcdAMD64FipsRecordBase btcdAMD64FipsRecord
  btcdAMD64FipsGetBase btcdAMD64FipsGet btcdAMD64FipsSetBase btcdAMD64FipsSet
  btcdAMD64Sha1WriteBase btcdAMD64Sha1Write btcdAMD64Sha1CheckSumBase btcdAMD64Sha1CheckSum
  btcdAMD64Sha1BlockBase btcdAMD64Sha1Block btcdAMD64SigStandardBase btcdAMD64SigStandard
  btcdAMD64Ripemd160WriteBase btcdAMD64Ripemd160Write btcdAMD64Ripemd160SumBase
  btcdAMD64Ripemd160Sum)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.RV64.Reflect (CodeNumeral)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

/-- The code of the engine, apart from the opcode. -/
def engine : List (Word × Array (BitVec 8)) :=
  [(btcdAMD64NewEngineBase, btcdAMD64NewEngine),
    (btcdAMD64CheckScriptParsesBase, btcdAMD64CheckScriptParses),
    (btcdAMD64PushOnlyBase, btcdAMD64PushOnly),
    (btcdAMD64ExecuteBase, btcdAMD64Execute), (btcdAMD64ExecuteLoopBase, btcdAMD64ExecuteLoop),
    (btcdAMD64EngineStepBase, btcdAMD64EngineStep),
    (btcdAMD64ExecuteOpcodeBase, btcdAMD64ExecuteOpcode),
    (btcdAMD64DispatchOpcodeBase, btcdAMD64DispatchOpcode),
    (btcdAMD64DropNBase, btcdAMD64DropN),
    (btcdAMD64CheckErrorConditionBase, btcdAMD64CheckErrorCondition),
    (btcdAMD64PopBoolBase, btcdAMD64PopBool),
    (btcdAMD64BuildWitnessProgramBase, btcdAMD64BuildWitnessProgram),
    (btcdAMD64IsWitnessProgramBase, btcdAMD64IsWitnessProgram),
    (btcdAMD64ExtractWitnessProgramInfoBase, btcdAMD64ExtractWitnessProgramInfo),
    (btcdAMD64FinalOpcodeDataBase, btcdAMD64FinalOpcodeData),
    (btcdAMD64CanonicalDataPushBase, btcdAMD64CanonicalDataPush),
    (btcdAMD64FetchInputPrevOutBase, btcdAMD64FetchInputPrevOut)]

/-- The code of opcodeCheckMultiSig that opcodeCheckSig does not use. -/
def multisig : List (Word × Array (BitVec 8)) :=
  [(btcdAMD64OpCheckMultiSigBase, btcdAMD64OpCheckMultiSig),
    (btcdAMD64StackPopIntBase, btcdAMD64StackPopInt),
    (btcdAMD64MakeScriptNumBase, btcdAMD64MakeScriptNum)]

/-- The code of a P2SH spend that the signature checks do not use. -/
def hashing : List (Word × Array (BitVec 8)) :=
  [(btcdAMD64OpcodeHash160Base, btcdAMD64OpcodeHash160),
    (btcdAMD64OpcodeEqualBase, btcdAMD64OpcodeEqual),
    (btcdAMD64OpcodeEqualVerifyBase, btcdAMD64OpcodeEqualVerify),
    (btcdAMD64AbstractVerifyBase, btcdAMD64AbstractVerify),
    (btcdAMD64GetStackBase, btcdAMD64GetStack), (btcdAMD64SetStackBase, btcdAMD64SetStack),
    (btcdAMD64DupNBase, btcdAMD64DupN), (btcdAMD64Hash160Base, btcdAMD64Hash160),
    (btcdAMD64GrowSliceBase, btcdAMD64GrowSlice),
    (btcdAMD64ConcatString2Base, btcdAMD64ConcatString2)]

/-- The code of all other opcodes. -/
def others : List (Word × Array (BitVec 8)) :=
  [(btcdAMD64PushIntBase, btcdAMD64PushInt), (btcdAMD64PopIfBoolBase, btcdAMD64PopIfBool),
    (btcdAMD64TypedSliceCopyBase, btcdAMD64TypedSliceCopy),
    (btcdAMD64ConcatString4Base, btcdAMD64ConcatString4), (btcdAMD64OverNBase, btcdAMD64OverN),
    (btcdAMD64RotNBase, btcdAMD64RotN), (btcdAMD64SwapNBase, btcdAMD64SwapN),
    (btcdAMD64TuckBase, btcdAMD64Tuck), (btcdAMD64RollNBase, btcdAMD64RollN),
    (btcdAMD64OpIfBase, btcdAMD64OpIf), (btcdAMD64OpNotIfBase, btcdAMD64OpNotIf),
    (btcdAMD64OpToAltStackBase, btcdAMD64OpToAltStack),
    (btcdAMD64OpFromAltStackBase, btcdAMD64OpFromAltStack),
    (btcdAMD64OpIfDupBase, btcdAMD64OpIfDup), (btcdAMD64OpPickBase, btcdAMD64OpPick),
    (btcdAMD64OpRollBase, btcdAMD64OpRoll), (btcdAMD64OpSizeBase, btcdAMD64OpSize),
    (btcdAMD64Op1AddBase, btcdAMD64Op1Add), (btcdAMD64Op1SubBase, btcdAMD64Op1Sub),
    (btcdAMD64OpNegateBase, btcdAMD64OpNegate), (btcdAMD64OpAbsBase, btcdAMD64OpAbs),
    (btcdAMD64OpNotBase, btcdAMD64OpNot), (btcdAMD64Op0NotEqualBase, btcdAMD64Op0NotEqual),
    (btcdAMD64OpAddBase, btcdAMD64OpAdd), (btcdAMD64OpSubBase, btcdAMD64OpSub),
    (btcdAMD64OpBoolAndBase, btcdAMD64OpBoolAnd), (btcdAMD64OpBoolOrBase, btcdAMD64OpBoolOr),
    (btcdAMD64OpNumEqualBase, btcdAMD64OpNumEqual),
    (btcdAMD64OpNumEqualVerifyBase, btcdAMD64OpNumEqualVerify),
    (btcdAMD64OpNumNotEqualBase, btcdAMD64OpNumNotEqual),
    (btcdAMD64OpLessThanBase, btcdAMD64OpLessThan),
    (btcdAMD64OpGreaterThanBase, btcdAMD64OpGreaterThan),
    (btcdAMD64OpLessThanOrEqualBase, btcdAMD64OpLessThanOrEqual),
    (btcdAMD64OpGreaterThanOrEqualBase, btcdAMD64OpGreaterThanOrEqual),
    (btcdAMD64OpMinBase, btcdAMD64OpMin), (btcdAMD64OpMaxBase, btcdAMD64OpMax),
    (btcdAMD64OpWithinBase, btcdAMD64OpWithin), (btcdAMD64OpRipemd160Base, btcdAMD64OpRipemd160),
    (btcdAMD64OpSha1Base, btcdAMD64OpSha1), (btcdAMD64OpSha256Base, btcdAMD64OpSha256),
    (btcdAMD64OpHash256Base, btcdAMD64OpHash256), (btcdAMD64Ripemd160Base, btcdAMD64Ripemd160),
    (btcdAMD64Sha1SumBase, btcdAMD64Sha1Sum), (btcdAMD64DoubleHashHBase, btcdAMD64DoubleHashH),
    (btcdAMD64OpCheckSigVerifyBase, btcdAMD64OpCheckSigVerify),
    (btcdAMD64OpCheckMultiSigVerifyBase, btcdAMD64OpCheckMultiSigVerify),
    (btcdAMD64OpCheckLockTimeVerifyBase, btcdAMD64OpCheckLockTimeVerify),
    (btcdAMD64OpCheckSequenceVerifyBase, btcdAMD64OpCheckSequenceVerify),
    (btcdAMD64OpcodeCheckSigAddBase, btcdAMD64OpcodeCheckSigAdd)]

/-- The code that only a witness program needs. -/
def native : List (Word × Array (BitVec 8)) :=
  [(btcdAMD64VerifyWitnessProgramBase, btcdAMD64VerifyWitnessProgram),
    (btcdAMD64PayToPubKeyHashScriptBase, btcdAMD64PayToPubKeyHashScript),
    (btcdAMD64GrowSliceBufBase, btcdAMD64GrowSliceBuf),
    (btcdAMD64MoveSliceNoScanBase, btcdAMD64MoveSliceNoScan),
    (btcdAMD64WitnessSignatureHashBase, btcdAMD64WitnessSignatureHash),
    (btcdAMD64WitnessSignatureHashFuncBase, btcdAMD64WitnessSignatureHashFunc),
    (btcdAMD64WriteVarBytesBase, btcdAMD64WriteVarBytes),
    (btcdAMD64WitnessSingleOutputFuncBase, btcdAMD64WitnessSingleOutputFunc),
    (btcdAMD64WriteTxOutBase, btcdAMD64WriteTxOut),
    (btcdAMD64NewBaseSegwitSigVerifierBase, btcdAMD64NewBaseSegwitSigVerifier),
    (btcdAMD64VerifySegwitV0Base, btcdAMD64VerifySegwitV0)]

/-- The code that only a key spend of a Taproot output needs. -/
def keySpend : List (Word × Array (BitVec 8)) :=
  [(btcdAMD64VerifyTaprootKeySpendBase, btcdAMD64VerifyTaprootKeySpend),
    (btcdAMD64NewTaprootSigVerifierBase, btcdAMD64NewTaprootSigVerifier),
    (btcdAMD64ParseTaprootSigAndPubKeyBase, btcdAMD64ParseTaprootSigAndPubKey),
    (btcdAMD64SchnorrParsePubKeyBase, btcdAMD64SchnorrParsePubKey),
    (btcdAMD64SchnorrSignatureParseBase, btcdAMD64SchnorrSignatureParse),
    (btcdAMD64TaprootSigVerifierVerifyBase, btcdAMD64TaprootSigVerifierVerify),
    (btcdAMD64TaprootSignatureHashBase, btcdAMD64TaprootSignatureHash),
    (btcdAMD64WriteDigestExtensionsBase, btcdAMD64WriteDigestExtensions),
    (btcdAMD64KeyPathWithAnnexBase, btcdAMD64KeyPathWithAnnex),
    (btcdAMD64WriteOutPointBase, btcdAMD64WriteOutPoint),
    (btcdAMD64BufferWriteByteBase, btcdAMD64BufferWriteByte),
    (btcdAMD64BufferWriteBase, btcdAMD64BufferWrite),
    (btcdAMD64BufferBytesBase, btcdAMD64BufferBytes),
    (btcdAMD64TaggedHashBase, btcdAMD64TaggedHash), (btcdAMD64HashBBase, btcdAMD64HashB),
    (btcdAMD64SchnorrVerifyBase, btcdAMD64SchnorrVerify)]

/-- The code that only a script path of a Taproot output needs. -/
def scriptPath : List (Word × Array (BitVec 8)) :=
  [(btcdAMD64ParseControlBlockFieldsBase, btcdAMD64ParseControlBlockFields),
    (btcdAMD64VerifyTaprootLeafCommitmentBase, btcdAMD64VerifyTaprootLeafCommitment),
    (btcdAMD64TapscriptRootHashBase, btcdAMD64TapscriptRootHash),
    (btcdAMD64TapLeafHashBase, btcdAMD64TapLeafHash),
    (btcdAMD64TapBranchHashBase, btcdAMD64TapBranchHash),
    (btcdAMD64TapTweakHashBase, btcdAMD64TapTweakHash),
    (btcdAMD64TaprootOutputKeyBase, btcdAMD64TaprootOutputKey),
    (btcdAMD64TaprootOutputKeyFromTweakBase, btcdAMD64TaprootOutputKeyFromTweak),
    (btcdAMD64BytesCompareBase, btcdAMD64BytesCompare),
    (btcdAMD64InterfaceEqualBase, btcdAMD64InterfaceEqual), (btcdAMD64ScanBase, btcdAMD64Scan)]

/-- The code that only the signature opcodes of a tapscript need. -/
def tapscript : List (Word × Array (BitVec 8)) :=
  [(btcdAMD64NewBaseTapscriptSigVerifierBase, btcdAMD64NewBaseTapscriptSigVerifier),
    (btcdAMD64VerifyTapscriptBase, btcdAMD64VerifyTapscript),
    (btcdAMD64ScriptPathWithAnnexBase, btcdAMD64ScriptPathWithAnnex),
    (btcdAMD64ScriptPathWithVersionBase, btcdAMD64ScriptPathWithVersion)]

/-- The functions that WriteVarBytes, WriteTxOut and WriteOutPoint defer. -/
def deferred : List (Word × Array (BitVec 8)) :=
  [(btcdAMD64WriteVarBytesDeferBase, btcdAMD64WriteVarBytesDefer),
    (btcdAMD64WriteTxOutDeferBase, btcdAMD64WriteTxOutDefer),
    (btcdAMD64WriteOutPointDeferBase, btcdAMD64WriteOutPointDefer)]

/-- The code of the callees of TaggedHash that nothing else uses. -/
def tagging : List (Word × Array (BitVec 8)) :=
  [(btcdAMD64HashSetBytesBase, btcdAMD64HashSetBytes),
    (btcdAMD64MapAccess2FastStrBase, btcdAMD64MapAccess2FastStr)]

/-- The code that only a write to a buffer needs: the growth of the slice and the
method that stores an int64. -/
def growing : List (Word × Array (BitVec 8)) :=
  [(btcdAMD64PutUint64Base, btcdAMD64PutUint64), (btcdAMD64BufferGrowBase, btcdAMD64BufferGrow),
    (btcdAMD64BufferGrowSliceBase, btcdAMD64BufferGrowSlice),
    (btcdAMD64BufferGrowSliceDeferBase, btcdAMD64BufferGrowSliceDefer),
    (btcdAMD64MemClearBase, btcdAMD64MemClear), (btcdAMD64GoRecoverBase, btcdAMD64GoRecover)]

/-- The code that computes the hashes of the transaction if the caller passes none. -/
def caching : List (Word × Array (BitVec 8)) :=
  [(btcdAMD64FetchPrevOutsBase, btcdAMD64FetchPrevOuts),
    (btcdAMD64NewTxSigHashesBodyBase, btcdAMD64NewTxSigHashesBody),
    (btcdAMD64HashOutputsBase, btcdAMD64HashOutputs),
    (btcdAMD64HashPrevOutsBase, btcdAMD64HashPrevOuts),
    (btcdAMD64HashSequenceBase, btcdAMD64HashSequence),
    (btcdAMD64HashInputAmountsBase, btcdAMD64HashInputAmounts),
    (btcdAMD64HashInputScriptsBase, btcdAMD64HashInputScripts)]

/-- The code that only the hash functions need. -/
def digests : List (Word × Array (BitVec 8)) :=
  [(btcdAMD64Sha256CheckSumBase, btcdAMD64Sha256CheckSum),
    (btcdAMD64Sha256BlockBase, btcdAMD64Sha256Block),
    (btcdAMD64FipsRecordBase, btcdAMD64FipsRecord), (btcdAMD64FipsGetBase, btcdAMD64FipsGet),
    (btcdAMD64FipsSetBase, btcdAMD64FipsSet), (btcdAMD64Sha1WriteBase, btcdAMD64Sha1Write),
    (btcdAMD64Sha1CheckSumBase, btcdAMD64Sha1CheckSum),
    (btcdAMD64Sha1BlockBase, btcdAMD64Sha1Block),
    (btcdAMD64SigStandardBase, btcdAMD64SigStandard),
    (btcdAMD64Ripemd160WriteBase, btcdAMD64Ripemd160Write),
    (btcdAMD64Ripemd160SumBase, btcdAMD64Ripemd160Sum)]

/-- The methods of btcd's signature cache and the functions of the runtime that they call.
The comparison of bytes is part of the code of CHECKSIG. -/
def remembering : List (Word × Array (BitVec 8)) :=
  [(btcdAMD64SigCacheCheckBase, btcdAMD64SigCacheCheck),
    (btcdAMD64SigCacheExistsBase, btcdAMD64SigCacheExists),
    (btcdAMD64SigCacheAddBase, btcdAMD64SigCacheAdd),
    (btcdAMD64SigCacheAddDeferBase, btcdAMD64SigCacheAddDefer),
    (btcdAMD64SemacquireReadBase, btcdAMD64SemacquireRead),
    (btcdAMD64ReadUnlockSlowBase, btcdAMD64ReadUnlockSlow),
    (btcdAMD64RWMutexLockBase, btcdAMD64RWMutexLock),
    (btcdAMD64RWMutexUnlockBase, btcdAMD64RWMutexUnlock),
    (btcdAMD64MapAccess2Base, btcdAMD64MapAccess2),
    (btcdAMD64MapIterStartBase, btcdAMD64MapIterStart),
    (btcdAMD64MapDeleteBase, btcdAMD64MapDelete),
    (btcdAMD64MapAssignBase, btcdAMD64MapAssign),
    (btcdAMD64BarrierMoveBase, btcdAMD64BarrierMove)]

/-- All code. -/
def code : List (Word × Array (BitVec 8)) :=
  OpCheckSig.texts ++ HashDriver.texts ++ Wire.texts ++ Wire.lendTexts ++ Wire.tagTexts ++
    engine ++ multisig ++ hashing ++ others ++ native ++ keySpend ++ scriptPath ++
    tapscript ++ deferred ++ tagging ++ growing ++ caching ++ digests ++ remembering

/-- The constants of the engine and of its opcodes. -/
def constants : List (Word × Array (BitVec 8)) :=
  [(btcdAMD64EngineTypeBase, btcdAMD64EngineType),
    (btcdAMD64ScriptPairTypeBase, btcdAMD64ScriptPairType),
    (btcdAMD64ErrorITabBase, btcdAMD64ErrorITab),
    (btcdAMD64OpcodeTargetsBase, btcdAMD64OpcodeTargets),
    (btcdAMD64SuccessBase, btcdAMD64Success),
    (GoElement.slice.base, GoElement.slice.image),
    (GoElement.parsedPointer.base, GoElement.parsedPointer.image),
    (GoType.parsed.base, GoType.parsed.image),
    (GoType.twenty.base, GoType.twenty.image),
    (btcdAMD64ExecuteTargetsBase, btcdAMD64ExecuteTargets),
    (btcdAMD64EqualVerifyNameBase, btcdAMD64EqualVerifyName),
    (btcdAMD64VerifyFailedBase, btcdAMD64VerifyFailed),
    (btcdAMD64IntTypeBase, btcdAMD64IntType), (btcdAMD64Bytes32TypeBase, btcdAMD64Bytes32Type)]

/-- The type descriptors that only a witness program needs. -/
def descriptors : List (Word × Array (BitVec 8)) :=
  [(GoType.options.base, GoType.options.image), (GoType.buffer.base, GoType.buffer.image),
    (GoType.annex.base, GoType.annex.image), (GoType.version.base, GoType.version.image),
    (GoType.verifier.base, GoType.verifier.image), (GoType.eight.base, GoType.eight.image),
    (GoType.four.base, GoType.four.image), (btcdAMD64Bytes3TypeBase, btcdAMD64Bytes3Type),
    (btcdAMD64SigHashesTypeBase, btcdAMD64SigHashesType)]

/-- The constants that only a key spend of a Taproot output needs. -/
def keyConstants : List (Word × Array (BitVec 8)) :=
  [(btcdAMD64WriterITabBase, btcdAMD64WriterITab),
    (btcdAMD64Int32TypeBase, btcdAMD64Int32Type),
    (btcdAMD64TapSighashTagBase, btcdAMD64TapSighashTag),
    (btcdAMD64TapSighashTextBase, btcdAMD64TapSighashText),
    (btcdAMD64ErrSighashTypeBase, btcdAMD64ErrSighashType),
    (btcdAMD64ErrSighashSingleBase, btcdAMD64ErrSighashSingle),
    (GoType.context.base, GoType.context.image)]

/-- The constants that only a script path of a Taproot output needs. -/
def pathConstants : List (Word × Array (BitVec 8)) :=
  [(btcdAMD64TapLeafTagBase, btcdAMD64TapLeafTag), (btcdAMD64TapLeafTextBase, btcdAMD64TapLeafText),
    (btcdAMD64TapBranchTagBase, btcdAMD64TapBranchTag),
    (btcdAMD64TapBranchTextBase, btcdAMD64TapBranchText),
    (btcdAMD64TapTweakTagBase, btcdAMD64TapTweakTag),
    (btcdAMD64TapTweakTextBase, btcdAMD64TapTweakText),
    (btcdAMD64ErrTweakRangeBase, btcdAMD64ErrTweakRange),
    (btcdAMD64ErrTweakInfinityBase, btcdAMD64ErrTweakInfinity),
    (btcdAMD64ErrorStringITabBase, btcdAMD64ErrorStringITab),
    (btcdAMD64ErrorStringPointerTypeBase, btcdAMD64ErrorStringPointerType)]

/-- The entries for an int32 and for an int64 in the jump tables of encoding/binary, and the
type descriptor of int64. -/
def integers : List (Word × Array (BitVec 8)) :=
  [(btcdAMD64BinarySizeInt32Base, btcdAMD64BinarySizeInt32),
    (btcdAMD64BinaryFastInt32Base, btcdAMD64BinaryFastInt32),
    (btcdAMD64Int64TypeBase, btcdAMD64Int64Type),
    (btcdAMD64BinarySizeInt64Base, btcdAMD64BinarySizeInt64),
    (btcdAMD64BinaryFastInt64Base, btcdAMD64BinaryFastInt64)]

/-- The table of tag hashes, the type of the table and the zero value of the runtime. -/
def tagData : List (Word × Array (BitVec 8)) :=
  (btcdAMD64TagMapTypeBase, btcdAMD64TagMapType) ::
    (btcdAMD64ZeroValue, Array.replicate 1024 0) :: tagTables

/-- All constants. -/
def data : List (Word × Array (BitVec 8)) :=
  OpCheckSig.tables ++ HashDriver.constants ++ Wire.tagTables ++ constants ++ descriptors ++
    keyConstants ++ pathConstants ++ integers ++ tagData

/-- The address of the goroutine. Its stack bound ends where the stack starts, so the byte that
the hash functions set lies in the free part of the stack. -/
def thread : Word := 0x79ffffffffe8

/-- The thread base. -/
def tls : Word := 0xf008

/-- The address of the allocator's counter. -/
def counter : Word := 0xfe0000

/-- The linked code of a block function. -/
def numeral (c : CodeNumeral) : Segment := ⟨BitVec.ofNat 64 c.base, c.size, fun j => c.bytes[j]!⟩

/-- The round constants of SHA-256. -/
def rounds : Segment :=
  ⟨GoSha256.constants.1, 256, fun j =>
    (BtcLean.Sha256.roundConstants[j / 4]!.toBitVec >>> (8 * (j % 4))).truncate 8⟩

/-- The tables of RIPEMD-160. -/
def orders : Segment :=
  ⟨GoRipemd160.tables.1, 2560, fun j =>
    (BitVec.ofNat 64 (Reflect.nth 0 (j / 8) RV64.GoRipemd160.tableEntries) >>>
      (8 * (j % 8))).truncate 8⟩

/-- The words and tables that the linker or the program start fills in, and the parts of the hash
functions that have no image. The last two are the bytes on the processor and on the FIPS mode. -/
def fields : List Segment :=
  [.field 0xf000 thread, .table btcdAMD64OpcodesBase btcdAMD64Opcodes,
    .field btcdAMD64Slot btcdAMD64OpcodesBase, .field btcdAMD64BinarySerializer 0,
    .field btcdAMD64Barrier 0, .field counter 0, .field btcdAMD64PrecomputedTags tagTable,
    numeral GoSha256.blockCode, numeral GoSha1.blockCode, numeral GoRipemd160.blockCode, rounds,
    orders, .image 0xfd59bf #[0, 0, 0, 0], .image 0xfd59c6 #[0]]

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

/-- The code lies in the text section. -/
theorem code_low : ∀ t ∈ code, 0x400000 ≤ t.1.toNat ∧ t.1.toNat + t.2.size ≤ 0xf00000 := by
  have all : code.all (fun t => decide (0x400000 ≤ t.1.toNat ∧
      t.1.toNat + t.2.size ≤ 0xf00000)) = true := by decide +kernel
  exact fun t mem => of_decide_eq_true (List.all_eq_true.mp all t mem)

end BtcLean.Impl.ISA.X86.Model
