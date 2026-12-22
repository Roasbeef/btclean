import BtcLean.Impl.ISA.RV64.EngineWitnessBaseVerifier
import BtcLean.Impl.ISA.Spend.TxBodyAt
import BtcLean.Impl.ISA.Spend.TxSubset
import BtcLean.Impl.ISA.SignatureImages
import BtcLean.Impl.ISA.LegacyImages
import BtcLean.Impl.ISA.LegacyCheckImages
import BtcLean.Impl.ISA.LegacySerializerImages
import BtcLean.Impl.ISA.BinaryWriterImages
import BtcLean.Impl.ISA.SerializerChannel

/-!
  # Executable signature callees in the RV64 transaction fixture

  Checked claims:
  * The same layout facts suffice for both signing callers.
  * The constructor, parser and verification targets all fit the original code region.
  * Interleaving them preserves every image used through the CHECKSIG call.
  * The interleaved layout retains all nine methods, errors.As and its
    trampoline, and the remaining bytes of the two target descriptors.
  * The same mapping installs both the legacy signing callees
    and the SINGLE and transaction copy descriptors.
  * All serializer and driver methods, descriptors and initial cache words fit.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {m heap : Memory} {z a s t u v w out : State} {x : Word} {n : Nat}

variable {body : TxBody} {input : TxIn}

/-- The additional linked methods in ascending address order. -/
def verifierImages : List Segment :=
  [.image btcdRV64ECDSASignatureParsesBase btcdRV64ECDSASignatureParses,
   .image btcdRV64ECDSAPubKeyParsesBase btcdRV64ECDSAPubKeyParses,
   .image btcdRV64CheckPubKeyEncodingBase btcdRV64CheckPubKeyEncoding,
   .image btcdRV64CheckSignatureEncodingBase btcdRV64CheckSignatureEncoding,
   .image btcdRV64SigVerifierVerifyBase btcdRV64SigVerifierVerify,
   .image btcdRV64ParseBaseSigAndPubkeyBase btcdRV64ParseBaseSigAndPubkey,
   .image btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier,
   .image btcdRV64NewBaseSigVerifierBase btcdRV64NewBaseSigVerifier,
   .image btcdRV64BaseSigVerifierVerifyBase btcdRV64BaseSigVerifierVerify]

/-- The linked parse-error text, its interface table, the two interface
words and the string header in ascending address order. -/
def verifierData : List Segment :=
  [.image btcdRV64ECDSAParseTextBase btcdRV64ECDSAParseText,
   .image btcdRV64ErrorStringITabBase btcdRV64ErrorStringITab,
   .image btcdRV64ErrECDSAParseBase btcdRV64ErrECDSAParse,
   .image btcdRV64ECDSAParseErrorBase btcdRV64ECDSAParseError]

/-- The existing digest layout supplies the first size word of the
error type. The new segments supply its remaining descriptor fields,
the pointer type, and the checked error-classification targets. -/
def verifierExtras : List Segment :=
  [.image btcdRV64ErrorsAsBase btcdRV64ErrorsAs,
   .image btcdRV64ErrorsAsTrampolineBase btcdRV64ErrorsAsTrampoline,
   .image btcdRV64ScriptErrorPointerTypeBase btcdRV64ScriptErrorPointerType,
   .image (btcdRV64ScriptErrorTypeBase + 8) (btcdRV64ScriptErrorType.extract 8 24)]

/-- The legacy signing callees and the memmove trampoline occupy
distinct addresses in the original executable range. -/
def legacyImages : List Segment :=
  [.image btcdRV64MemmoveBase btcdRV64Memmove,
   .image btcdRV64MemmoveTrampolineBase btcdRV64MemmoveTrampoline,
   .image btcdRV64PushEncodingBase btcdRV64PushEncoding,
   .image btcdRV64ScriptOpEndBase btcdRV64ScriptOpEnd,
   .image btcdRV64FindAndDeleteBase btcdRV64FindAndDelete,
   .image btcdRV64RemoveSignatureBase btcdRV64RemoveSignature,
   .image btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash,
   .image btcdRV64CheckSignatureBase btcdRV64CheckSignature]

/-- The digest helper uses the first two targets on the normal
branch and the array descriptor on the exceptional SINGLE branch.
The other four images describe the pointer tables and copied records. -/
def signingImages : List Segment :=
  [.image btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw,
   .image btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx,
   .image btcdRV64TxInPointerTypeBase btcdRV64TxInPointerType,
   .image btcdRV64TxOutPointerTypeBase btcdRV64TxOutPointerType,
   .image btcdRV64SingleTypeBase btcdRV64SingleType,
   .image btcdRV64TxOutTypeBase btcdRV64TxOutType,
   .image btcdRV64TxInTypeBase btcdRV64TxInType]

/-- The hash driver, serialization callback, two call trampolines and
wire methods occupy separate aligned parts of the executable image. -/
def serializerImages : List Segment :=
  [.image btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw,
   .image btcdRV64ReturnBufferBase btcdRV64ReturnBuffer,
   .image btcdRV64WriteVarIntBufBase btcdRV64WriteVarIntBuf,
   .image btcdRV64WriteVarBytesBufBase btcdRV64WriteVarBytesBuf,
   .image btcdRV64TxEncodeBase btcdRV64TxEncode,
   .image btcdRV64TxEncodeDeferBase btcdRV64TxEncodeDefer,
   .image btcdRV64TxEncodeBodyBase btcdRV64TxEncodeBody,
   .image btcdRV64WriteOutPointBufBase btcdRV64WriteOutPointBuf,
   .image btcdRV64WriteTxInBufBase btcdRV64WriteTxInBuf,
   .image btcdRV64WriteTxOutBufBase btcdRV64WriteTxOutBuf,
   .image btcdRV64CalcSignatureHashFuncBase btcdRV64CalcSignatureHashFunc,
   .image btcdRV64DoubleHashRawTrampolineBase btcdRV64DoubleHashRawTrampoline,
   .image btcdRV64TxEncodeTrampolineBase btcdRV64TxEncodeTrampoline]

/-- The driver installs the linked methods, their jump stubs, the type
records and the initial empty writer cache. -/
def driverImages : List Segment :=
  [.image btcdRV64TypeAssertBase btcdRV64TypeAssert,
   .image btcdRV64TypeAssertTrampolineBase btcdRV64TypeAssertTrampoline,
   .image btcdRV64ShaResetTrampolineBase btcdRV64ShaResetTrampoline,
   .image btcdRV64ShaSumTrampolineBase btcdRV64ShaSumTrampoline,
   .image btcdRV64ShaResetBase btcdRV64ShaReset,
   .image btcdRV64ShaWriteBase btcdRV64ShaWrite,
   .image btcdRV64ShaSumBase btcdRV64ShaSum,
   .image btcdRV64WriterTypeBase btcdRV64WriterType,
   .image btcdRV64ShaDigestTypeBase btcdRV64ShaDigestType,
   .image btcdRV64ShaDigestPointerTypeBase btcdRV64ShaDigestPointerType,
   .image btcdRV64WriterITabBase btcdRV64WriterITab,
   .image btcdRV64HashITabBase btcdRV64HashITab,
   .image btcdRV64WriterAssertBase btcdRV64WriterAssert,
   .field btcdRV64EmptyAssertCache 0,
   .field (btcdRV64EmptyAssertCache + 8) 0,
   .field (btcdRV64EmptyAssertCache + 16) 0]

/-- Nine linked helpers, two mapped type records and the initialized
pool variable accompany the transaction encoder. The field models
the open buffered channel after startup, separately from file bytes. -/
def channelImages : List Segment :=
  [.image btcdRV64SelectSendBase btcdRV64SelectSend,
   .image btcdRV64SelectRecvBase btcdRV64SelectRecv,
   .image btcdRV64BinaryWriteBase btcdRV64BinaryWrite,
   .image btcdRV64BinaryFastBase btcdRV64BinaryFast,
   .image btcdRV64BinaryDataSizeBase btcdRV64BinaryDataSize,
   .image btcdRV64PutUint32Base btcdRV64PutUint32,
   .image btcdRV64SelectRecvTrampolineBase btcdRV64SelectRecvTrampoline,
   .image btcdRV64SelectSendTrampolineBase btcdRV64SelectSendTrampoline,
   .image btcdRV64BinaryWriteTrampolineBase btcdRV64BinaryWriteTrampoline,
   .image btcdRV64Uint32TypeBase btcdRV64Uint32Type,
   .image btcdRV64LittleEndianITabBase btcdRV64LittleEndianITab,
   .field btcdRV64BinarySerializer SerializerChannel.channel]

/-- The linked signature dispatcher and the crypto primitive it selects. -/
def proofImages : List Segment :=
  [.image btcdRV64ECDSAVerifyBase btcdRV64ECDSAVerify,
   .image btcdRV64VerifySigCheckBase btcdRV64VerifySigCheck]

/-- Merge the new images into the existing mapping without moving any symbol. -/
def verifierSegments : List Segment :=
  List.insertionSort (fun a b => a.start.toNat ≤ b.start.toNat)
    (((legacyImages ++ (signingImages ++ (serializerImages ++
      (driverImages ++ (channelImages ++ (proofImages ++ DigestLayout.segments)))))) ++
      verifierExtras) ++
      (verifierImages ++ verifierData))

/-- The linked segments are disjoint between the script storage and the input table. -/
theorem verifierFits :
    Segment.ordered 0xf000 (verifierSegments ++ [.field 0x1000000 0x4000]) = true := by
  decide +kernel

/-- This caller installs both the signature text and the nested transaction records. -/
def verifierMemory (body : TxBody) (i : Nat) (input : TxIn) (sig h : List UInt8) : Memory :=
  TxFixture.memory body i input sig (Script.payToPubKeyHashScript h) verifierSegments

/-- Both the original digest layout and the extra methods are installed in the same memory. -/
theorem verifierInstalled (valid : i < body.inputs.val.length)
    (fit : body.inputs.val.length ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) (input : TxIn) :
    Segment.Installed (verifierMemory body i input sig h)
      (DigestLayout.parts i body.inputs.val.length sig (Script.payToPubKeyHashScript h)) ∧
    Segment.Installed (verifierMemory body i input sig h) verifierImages := by
  have small := unlock.pairLength.trans (by decide : 1050 ≤ 10000)
  have bound := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have all : Segment.Installed (verifierMemory body i input sig h)
      (SplitFixture.parts i body.inputs.val.length sig (Script.payToPubKeyHashScript h)
        verifierSegments) :=
    .overlay (SplitFixture.ordered valid fit small bound verifierFits)
  constructor
  · apply all.subset (DigestLayout.ordered valid fit small bound)
    apply SplitFixture.parts_subset
    intro seg mem
    rw [verifierSegments, List.mem_insertionSort, List.mem_append]
    exact Or.inl (List.mem_append.mpr
      (.inl (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_right _ mem))))))))
  · apply all.subset (by decide +kernel)
    intro seg mem
    have seen : seg ∈ verifierSegments := by
      rw [verifierSegments, List.mem_insertionSort, List.mem_append]
      exact Or.inr (List.mem_append.mpr (.inl mem))
    exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl seen)))

/-- Each additional linked method is mapped, executable and protected from caller writes. -/
theorem verifierCode {a : Word} {bytes : Array (BitVec 8)}
    (ok : Segment.Installed m verifierImages)
    (j : Nat) (idx : verifierImages[j]? = some (.image a bytes)) :
    Loaded live old m a bytes (TextAccess permissions a bytes.size) := by
  have all : verifierImages.all (fun s => decide (s.start.toNat % 2 = 0 ∧
      0x10000 ≤ s.start.toNat ∧ s.start.toNat + s.size ≤ 0x400000)) = true := by
    decide +kernel
  have fit : a.toNat % 2 = 0 ∧ 0x10000 ≤ a.toNat ∧ a.toNat + bytes.size ≤ 0x400000 :=
    of_decide_eq_true (List.all_eq_true.mp all _ (List.mem_iff_getElem?.mpr ⟨j, idx⟩))
  have after : old.toNat + 296 ≤ a.toNat := le_trans (by decide) fit.2.1
  refine ⟨ok.mapped idx, ⟨fit.1, interval (by omega) ?_⟩,
    high (by omega) (by omega), separate (by decide) (by omega) (.inl after)⟩
  intro x lo hi
  exact ⟨fit.2.1.trans lo, hi.trans_le fit.2.2⟩

/-- The signing helpers read their own installed images and the original
transaction fields. Other methods may share this caller's memory. -/
structure SigningLayout (m : Memory) (body : TxBody) (i : Nat) (input : TxIn)
    (sig h : List UInt8) : Prop where
  /-- The verifier text and data occupy their linked addresses. -/
  verifier : Segment.Installed m (SplitFixture.parts i body.inputs.val.length sig
    (Script.payToPubKeyHashScript h) verifierSegments)
  /-- The original tokenizer tables and digest helpers are installed. -/
  digest : Segment.Installed m (DigestLayout.parts i body.inputs.val.length sig
    (Script.payToPubKeyHashScript h))
  /-- Retaining the transaction regions recovers the selected transaction. -/
  bodyAt : ∀ {out}, body.inputs.val[i]? = some input → input.scriptSig.code.val = sig →
    TxFixture.Kept m out → TxFixture.BodyAt out 0x2000 i body

/-- The original verifier fixture supplies the shared signing layout. -/
theorem SigningLayout.fixture {addr : Word} (tx : TxFixture.BodyAt heap addr i body)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) (input : TxIn) :
    SigningLayout (verifierMemory body i input sig h) body i input sig h := by
  have fit := tx.limits.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  have small := unlock.pairLength.trans (by decide : 1050 ≤ 10000)
  have short := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  exact ⟨.overlay (SplitFixture.ordered tx.valid fit small short verifierFits),
    (verifierInstalled tx.valid fit unlock size input).1,
    fun selected script kept =>
      TxFixture.bodyAt tx.limits selected script small short verifierFits kept⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
