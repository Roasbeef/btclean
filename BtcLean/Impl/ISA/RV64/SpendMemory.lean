import BtcLean.Impl.ISA.AmountImages
import BtcLean.Impl.ISA.ConditionalImages
import BtcLean.Impl.ISA.GrowImages
import BtcLean.Impl.ISA.HandlerImages
import BtcLean.Impl.ISA.InterfaceImages
import BtcLean.Impl.ISA.LegacyCheckImages
import BtcLean.Impl.ISA.MultisigImages
import BtcLean.Impl.ISA.PinnedMemory
import BtcLean.Impl.ISA.ProgramImages
import BtcLean.Impl.ISA.PushOnlyImages
import BtcLean.Impl.ISA.RV64.DoubleHashImage
import BtcLean.Impl.ISA.RV64.ExecuteMemEqualAny
import BtcLean.Impl.ISA.RV64.GoType
import BtcLean.Impl.ISA.RV64.SpendWit
import BtcLean.Impl.ISA.RV64.TagTable
import BtcLean.Impl.ISA.SavedStackImages
import BtcLean.Impl.ISA.SegwitImages
import BtcLean.Impl.ISA.TaprootImages
import BtcLean.Impl.ISA.TokenizerTables
import BtcLean.Impl.ISA.WireImages

/-!
  # A memory for a P2SH, P2WPKH or P2WSH spend in btcd on RV64

  The memory has the pinned code, types and tables of btcd, a transaction with
  one input and one output, the two scripts, three witness items and the cached
  hashes. Its purpose is to show that the assumptions of the theorems can hold together.

  Checked claims:
  * No two of the ranges overlap, for every unlocking script of at most 10000
    bytes and every locking script.
-/

namespace BtcLean.Impl.ISA.RV64.Example

open BtcLean.Impl.ISA.Pinned (words words_size)
open BtcLean.Impl.ISA.RV64.Execute (vectorFlag)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

/-- The bytes of a script. -/
def octets (l : List UInt8) : Array (BitVec 8) := (l.map UInt8.toBitVec).toArray

/-- The bytes of the opcode table. -/
def opcodeBytes : Array (BitVec 8) :=
  Array.ofFn fun i : Fin (256 * 32) =>
    (btcdRV64Opcodes[i.val / 32]! >>> (8 * (i.val % 32))).truncate 8

/-- The pinned code that a spend needs beside the code of the double hash. -/
def code : List (Word × Array (BitVec 8)) :=
  [(btcdRV64NewEngineBase, btcdRV64NewEngine),
    (btcdRV64CheckScriptParsesBase, btcdRV64CheckScriptParses),
    (btcdRV64NextBase, btcdRV64Next),
    (btcdRV64PushOnlyBase, btcdRV64PushOnly),
    (btcdRV64ExecuteBase, btcdRV64Execute),
    (btcdRV64ExecuteLoopBase, btcdRV64ExecuteLoop),
    (btcdRV64EngineStepBase, btcdRV64EngineStep),
    (btcdRV64ExecuteOpcodeBase, btcdRV64ExecuteOpcode),
    (btcdRV64DispatchOpcodeBase, btcdRV64DispatchOpcode),
    (btcdRV64CheckErrorConditionBase, btcdRV64CheckErrorCondition),
    (btcdRV64PopBoolBase, btcdRV64PopBool),
    (btcdRV64NipNBase, btcdRV64NipN),
    (btcdRV64GrowSliceTrampolineBase, btcdRV64GrowSliceTrampoline),
    (btcdRV64GrowSliceBase, btcdRV64GrowSlice),
    (btcdRV64GetStackBase, btcdRV64GetStack),
    (btcdRV64SetStackBase, btcdRV64SetStack),
    (btcdRV64DropNBase, btcdRV64DropN),
    (btcdRV64ConvTTrampolineBase, btcdRV64ConvTTrampoline),
    (btcdRV64ConvTBase, btcdRV64ConvT),
    (btcdRV64OpcodeHash160Base, btcdRV64OpcodeHash160),
    (btcdRV64OpcodeEqualBase, btcdRV64OpcodeEqual),
    (btcdRV64Hash160Base, btcdRV64Hash160),
    (btcdRV64MemEqualTrampolineBase, btcdRV64MemEqualTrampoline),
    (btcdRV64MemEqualBase, btcdRV64MemEqual),
    (btcdRV64OpcodeEqualVerifyBase, btcdRV64OpcodeEqualVerify),
    (btcdRV64AbstractVerifyBase, btcdRV64AbstractVerify),
    (btcdRV64ConcatString2TrampolineBase, btcdRV64ConcatString2Trampoline),
    (btcdRV64ConcatString2Base, btcdRV64ConcatString2),
    (btcdRV64DupNBase, btcdRV64DupN),
    (btcdRV64CheckSignatureEncodingBase, btcdRV64CheckSignatureEncoding),
    (btcdRV64CheckPubKeyEncodingBase, btcdRV64CheckPubKeyEncoding),
    (btcdRV64ParseBaseSigAndPubkeyBase, btcdRV64ParseBaseSigAndPubkey),
    (btcdRV64ParseBaseSigVerifierBase, btcdRV64ParseBaseSigVerifier),
    (btcdRV64NewBaseSigVerifierBase, btcdRV64NewBaseSigVerifier),
    (btcdRV64ECDSAPubKeyParsesBase, btcdRV64ECDSAPubKeyParses),
    (btcdRV64ECDSASignatureParsesBase, btcdRV64ECDSASignatureParses),
    (btcdRV64NewBaseSegwitSigVerifierBase, btcdRV64NewBaseSegwitSigVerifier),
    (btcdRV64CalcSignatureHashBase, btcdRV64CalcSignatureHash),
    (btcdRV64ShallowCopyTxBase, btcdRV64ShallowCopyTx),
    (btcdRV64OpcodeCheckSigBase, btcdRV64OpcodeCheckSig),
    (btcdRV64SigVerifierVerifyBase, btcdRV64SigVerifierVerify),
    (btcdRV64ErrorsAsTrampolineBase, btcdRV64ErrorsAsTrampoline),
    (btcdRV64ErrorsAsBase, btcdRV64ErrorsAs),
    (btcdRV64BaseSigVerifierVerifyBase, btcdRV64BaseSigVerifierVerify),
    (btcdRV64CheckSignatureBase, btcdRV64CheckSignature),
    (btcdRV64VerifySigCheckBase, btcdRV64VerifySigCheck),
    (btcdRV64ECDSAVerifyBase, btcdRV64ECDSAVerify),
    (btcdRV64RemoveSignatureBase, btcdRV64RemoveSignature),
    (btcdRV64FindAndDeleteBase, btcdRV64FindAndDelete),
    (btcdRV64ScriptOpEndBase, btcdRV64ScriptOpEnd),
    (btcdRV64MemmoveTrampolineBase, btcdRV64MemmoveTrampoline),
    (btcdRV64MemmoveBase, btcdRV64Memmove),
    (btcdRV64PushEncodingBase, btcdRV64PushEncoding),
    (btcdRV64RemoveOpcodeRawBase, btcdRV64RemoveOpcodeRaw),
    (btcdRV64BuildWitnessProgramBase, btcdRV64BuildWitnessProgram),
    (btcdRV64IsWitnessProgramBase, btcdRV64IsWitnessProgram),
    (btcdRV64ExtractWitnessProgramInfoBase, btcdRV64ExtractWitnessProgramInfo),
    (btcdRV64FetchInputPrevOutBase, btcdRV64FetchInputPrevOut),
    (btcdRV64VerifyWitnessProgramBase, btcdRV64VerifyWitnessProgram),
    (btcdRV64PayToPubKeyHashScriptBase, btcdRV64PayToPubKeyHashScript),
    (btcdRV64GrowSliceBufTrampolineBase, btcdRV64GrowSliceBufTrampoline),
    (btcdRV64GrowSliceBufBase, btcdRV64GrowSliceBuf),
    (btcdRV64MoveSliceNoScanTrampolineBase, btcdRV64MoveSliceNoScanTrampoline),
    (btcdRV64MoveSliceNoScanBase, btcdRV64MoveSliceNoScan),
    (btcdRV64WitnessSignatureHashFuncBase, btcdRV64WitnessSignatureHashFunc),
    (btcdRV64WriteVarBytesBase, btcdRV64WriteVarBytes),
    (btcdRV64VerifySegwitV0Base, btcdRV64VerifySegwitV0),
    (btcdRV64WitnessSignatureHashBase, btcdRV64WitnessSignatureHash),
    (btcdRV64WitnessSingleOutputFuncBase, btcdRV64WitnessSingleOutputFunc),
    (btcdRV64WriteTxOutBase, btcdRV64WriteTxOut),
    (btcdRV64OpCheckMultiSigBase, btcdRV64OpCheckMultiSig),
    (btcdRV64StackPopIntBase, btcdRV64StackPopInt),
    (btcdRV64MakeScriptNumBase, btcdRV64MakeScriptNum),
    (btcdRV64PushIntBase, btcdRV64PushInt),
    (btcdRV64VerifyTaprootKeySpendBase, btcdRV64VerifyTaprootKeySpend),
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
    (btcdRV64TaggedHashBase, btcdRV64TaggedHash),
    (btcdRV64HashBBase, btcdRV64HashB),
    (btcdRV64SchnorrParsePubKeyBase, btcdRV64SchnorrParsePubKey),
    (btcdRV64SchnorrSignatureParseBase, btcdRV64SchnorrSignatureParse),
    (btcdRV64SchnorrVerifyBase, btcdRV64SchnorrVerify),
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
    (btcdRV64InterfaceEqualBase, btcdRV64InterfaceEqual),
    (btcdRV64ScanBase, btcdRV64Scan),
    (btcdRV64ConcatString4TrampolineBase, btcdRV64ConcatString4Trampoline),
    (btcdRV64ConcatString4TrampolineBase, btcdRV64ConcatString4Trampoline),
    (btcdRV64ConcatString4Base, btcdRV64ConcatString4),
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
    (btcdRV64ShaWriteTrampolineBase, btcdRV64ShaWriteTrampoline)]

/-- The pinned types and tables that a spend needs beside those of the double
hash. The write barrier is off, and the processor has no vector unit. -/
def data : List (Word × Array (BitVec 8)) :=
  [(btcdRV64EngineTypeBase, btcdRV64EngineType),
    (btcdRV64ScriptPairTypeBase, btcdRV64ScriptPairType),
    (btcdRV64ByteSliceTypeBase, btcdRV64ByteSliceType),
    (btcdRV64ScriptErrorTypeBase, btcdRV64ScriptErrorType),
    (btcdRV64DigestTypeBase, btcdRV64DigestType),
    (btcdRV64TrueTypeBase, btcdRV64TrueType),
    (btcdRV64ScriptErrorPointerTypeBase, btcdRV64ScriptErrorPointerType),
    (btcdRV64ErrECDSAParseBase, btcdRV64ErrECDSAParse),
    (btcdRV64SingleTypeBase, btcdRV64SingleType),
    (btcdRV64TxInPointerTypeBase, btcdRV64TxInPointerType),
    (btcdRV64TxOutPointerTypeBase, btcdRV64TxOutPointerType),
    (btcdRV64TxInTypeBase, btcdRV64TxInType),
    (btcdRV64TxOutTypeBase, btcdRV64TxOutType),
    (btcdRV64ErrorITabBase, btcdRV64ErrorITab),
    (btcdRV64SuccessBase, btcdRV64Success),
    (btcdRV64ParsedSigPointerTypeBase, btcdRV64ParsedSigPointerType),
    (btcdRV64ParsedSigTypeBase, btcdRV64ParsedSigType),
    (btcdRV64Barrier, #[0, 0, 0, 0]),
    (btcdRV64Bytes3TypeBase, btcdRV64Bytes3Type),
    (btcdRV64TaprootOptionsTypeBase, btcdRV64TaprootOptionsType),
    (btcdRV64BufferTypeBase, btcdRV64BufferType),
    (btcdRV64AnnexClosureTypeBase, btcdRV64AnnexClosureType),
    (btcdRV64VersionClosureTypeBase, btcdRV64VersionClosureType),
    (btcdRV64TaprootVerifierTypeBase, btcdRV64TaprootVerifierType),
    (btcdRV64Bytes8TypeBase, btcdRV64Bytes8Type),
    (btcdRV64Bytes4TypeBase, btcdRV64Bytes4Type),
    (btcdRV64TaprootContextTypeBase, btcdRV64TaprootContextType),
    (btcdRV64WriterITabBase, btcdRV64WriterITab),
    (btcdRV64Int32TypeBase, btcdRV64Int32Type),
    (btcdRV64TapSighashTagBase, btcdRV64TapSighashTag),
    (btcdRV64TapSighashTextBase, btcdRV64TapSighashText),
    (btcdRV64ErrSighashTypeBase, btcdRV64ErrSighashType),
    (btcdRV64ErrSighashSingleBase, btcdRV64ErrSighashSingle),
    (btcdRV64ErrTweakRangeBase, btcdRV64ErrTweakRange),
    (btcdRV64ErrTweakInfinityBase, btcdRV64ErrTweakInfinity),
    (btcdRV64TapLeafTagBase, btcdRV64TapLeafTag),
    (btcdRV64TapLeafTextBase, btcdRV64TapLeafText),
    (btcdRV64TapBranchTagBase, btcdRV64TapBranchTag),
    (btcdRV64TapBranchTextBase, btcdRV64TapBranchText),
    (btcdRV64TapTweakTagBase, btcdRV64TapTweakTag),
    (btcdRV64TapTweakTextBase, btcdRV64TapTweakText),
    (vectorFlag, #[0]),
    (btcdRV64Slot, words [btcdRV64OpcodesBase]),
    (btcdRV64Int64TypeBase, btcdRV64Int64Type),
    (btcdRV64Bytes32TypeBase, btcdRV64Bytes32Type),
    (btcdRV64BinaryLowHashBase, btcdRV64BinaryLowHash),
    (btcdRV64BinaryHighHashBase, btcdRV64BinaryHighHash),
    (btcdRV64TagMapTypeBase, btcdRV64TagMapType),
    (btcdRV64ErrorStringITabBase, btcdRV64ErrorStringITab),
    (btcdRV64ErrorStringPointerTypeBase, btcdRV64ErrorStringPointerType),
    (Runtime.tagTable, Runtime.tagHeader),
    (Runtime.tagGroup, Runtime.tagEntries),
    (btcdRV64PrecomputedTags, words [Runtime.tagTable])]

/-- The linked code, types and tables. -/
def linked : List (Word × Array (BitVec 8)) := Digest.images ++ (code ++ data)

/-- The first bytes of the goroutine, the transaction, the witness, the cached
hashes and the two scripts. The output of the transaction pays to the same
locking script. -/
def spend (unlocking locking : List UInt8) (wit : Wit) : List (Word × Array (BitVec 8)) :=
  [(0x30000010, words [0]),
    (0x40000000, words [1, 0x40000100, 1, 1, 0x40000140, 1, 1, 0]),
    (0x40000100, words [0x40000200]),
    (0x40000140, words [0x40000300]),
    (0x40000200, words [0, 0, 0, 0, 0, 0x40010000, BitVec.ofNat 64 unlocking.length,
      BitVec.ofNat 64 unlocking.length, 0x40000400, BitVec.ofNat 64 wit.count,
      BitVec.ofNat 64 wit.count, 0xffffffff]),
    (0x40000300, words [5000, 0x40020000, BitVec.ofNat 64 locking.length,
      BitVec.ofNat 64 locking.length]),
    (0x40010000, octets unlocking),
    (0x40020000, octets locking),
    (0x40000400, words [0x40001000, BitVec.ofNat 64 wit.sig.length, BitVec.ofNat 64 wit.sig.length,
      0x40002000, BitVec.ofNat 64 wit.key.length, BitVec.ofNat 64 wit.key.length,
      0x40003000, BitVec.ofNat 64 wit.script.length, BitVec.ofNat 64 wit.script.length]),
    (0x40001000, octets wit.sig),
    (0x40002000, octets wit.key),
    (0x40003000, octets wit.script),
    (0x40000500, octets wit.sums)]

/-- All ranges. -/
def pieces (unlocking locking : List UInt8) (wit : Wit) : List (Word × Array (BitVec 8)) :=
  linked ++ (btcdRV64OpcodesBase, opcodeBytes) :: spend unlocking locking wit

/-- Each byte takes one byte. -/
theorem octets_size {l : List UInt8} : (octets l).size = l.length := by
  simp [octets]

/-- The table has 256 records of 32 bytes. -/
theorem opcodes_size : opcodeBytes.size = 8192 := Array.size_ofFn

private theorem low_apart : Pinned.Separate (Pinned.sizes linked) := by
  decide +kernel

private theorem low_fit : ∀ a ∈ Pinned.sizes linked,
    (a.1 + a.2 ≤ btcdRV64OpcodesBase.toNat ∨ btcdRV64OpcodesBase.toNat + 8192 ≤ a.1) ∧
      a.1 + a.2 ≤ 0x10000000 := by
  decide +kernel

/-- No two ranges overlap. -/
theorem separate {unlocking locking : List UInt8} {wit : Wit} (one : unlocking.length ≤ 10000) :
    Pinned.Separate (Pinned.sizes (pieces unlocking locking wit)) := by
  obtain ⟨count, sig, key, script, sums, sigShort, keyShort, scriptShort, full⟩ := wit
  rw [pieces, Pinned.sizes, List.map_append]
  refine List.pairwise_append.mpr ⟨low_apart, ?_, fun a mem b other => ?_⟩
  · simp only [spend, List.map_cons, List.map_nil, words_size, octets_size, opcodes_size,
      List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.length_cons,
      List.length_nil, forall_eq_or_imp, forall_eq, BitVec.reduceToNat, btcdRV64OpcodesBase]
    constructor
    · simp
    · simp
      omega
  · have := low_fit a mem
    simp only [spend, List.map_cons, List.map_nil, words_size, octets_size, opcodes_size,
      List.mem_cons, List.not_mem_nil, or_false, List.length_cons, List.length_nil,
      BitVec.reduceToNat] at other
    rcases other with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl <;>
      dsimp only <;> omega

end BtcLean.Impl.ISA.RV64.Example
