import BtcLean.Impl.ISA.LegacyCheckImages
import BtcLean.Impl.ISA.X86.EngineWitnessBaseVerifier
import BtcLean.Impl.ISA.Spend.TxBodyAt
import BtcLean.Impl.ISA.Spend.TxSubset
import BtcLean.Impl.ISA.SignatureImages
import BtcLean.Impl.ISA.LegacyImages
import BtcLean.Impl.ISA.LegacySerializerImages
import BtcLean.Impl.ISA.BinaryWriterImages
import BtcLean.Impl.ISA.SerializerChannel

/-!
  # Adding the x86-64 verifier images to the selected transaction

  Checked claims:
  * The same layout facts suffice for both signing callers.
  * All linked segments are disjoint and preserve the digest caller's exact addresses.
  * The six additional parser and verification routines are executable and mapped
    alongside the transaction and both original script slices.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

open BtcLean.Impl.ISA.RV64.EngineWitness (high low interval)
variable {body : TxBody} {input : TxIn}

/-- The additional linked methods in ascending address order. -/
def verifierImages : List Segment :=
  [.image btcdAMD64ECDSASignatureParsesBase btcdAMD64ECDSASignatureParses,
   .image btcdAMD64ECDSAPubKeyParsesBase btcdAMD64ECDSAPubKeyParses,
   .image btcdAMD64CheckSignatureEncodingBase btcdAMD64CheckSignatureEncoding,
   .image btcdAMD64ParseBaseSigAndPubkeyBase btcdAMD64ParseBaseSigAndPubkey,
   .image btcdAMD64ParseBaseSigVerifierBase btcdAMD64ParseBaseSigVerifier,
   .image btcdAMD64BaseSigVerifierVerifyBase btcdAMD64BaseSigVerifierVerify]

/-- The file-backed key-parse error variable, interface table, object
header and message, listed here in ascending address order. -/
def verifierData : List Segment :=
  [.image btcdAMD64ECDSAParseTextBase btcdAMD64ECDSAParseText,
   .image btcdAMD64ErrorStringITabBase btcdAMD64ErrorStringITab,
   .image btcdAMD64ErrECDSAParseBase btcdAMD64ErrECDSAParse,
   .image btcdAMD64ECDSAParseErrorBase btcdAMD64ECDSAParseError]

/-- Classification uses the linked method, target pointer type and
the 16-byte suffix following the already installed word giving the struct size of 24. -/
def verifierExtras : List Segment :=
  [.image btcdAMD64ErrorsAsBase btcdAMD64ErrorsAs,
   .image btcdAMD64ScriptErrorPointerTypeBase btcdAMD64ScriptErrorPointerType,
   .image (btcdAMD64ScriptErrorTypeBase + 8) (btcdAMD64ScriptErrorType.extract 8 24)]

/-- These helpers follow the call from the embedded verifier through
signature deletion, legacy digest construction and verification. -/
def legacyImages : List Segment :=
  [.image btcdAMD64MemmoveBase btcdAMD64Memmove,
   .image btcdAMD64PushEncodingBase btcdAMD64PushEncoding,
   .image btcdAMD64ScriptOpEndBase btcdAMD64ScriptOpEnd,
   .image btcdAMD64FindAndDeleteBase btcdAMD64FindAndDelete,
   .image btcdAMD64RemoveSignatureBase btcdAMD64RemoveSignature,
   .image btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash,
   .image btcdAMD64CheckSignatureBase btcdAMD64CheckSignature]

/-- The two ordinary signing helpers, four transaction types and the
missing-output array descriptor are listed in address order. -/
def signingImages : List Segment :=
  [.image btcdAMD64RemoveOpcodeRawBase btcdAMD64RemoveOpcodeRaw,
   .image btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx,
   .image btcdAMD64TxInPointerTypeBase btcdAMD64TxInPointerType,
   .image btcdAMD64TxOutPointerTypeBase btcdAMD64TxOutPointerType,
   .image btcdAMD64SingleTypeBase btcdAMD64SingleType,
   .image btcdAMD64TxOutTypeBase btcdAMD64TxOutType,
   .image btcdAMD64TxInTypeBase btcdAMD64TxInType]

/-- The digest callback, hash driver, legacy encoder and supporting
wire writers form one address-ordered group. -/
def serializerImages : List Segment :=
  [.image btcdAMD64DoubleHashRawBase btcdAMD64DoubleHashRaw,
   .image btcdAMD64ReturnBufferBase btcdAMD64ReturnBuffer,
   .image btcdAMD64WriteVarIntBufBase btcdAMD64WriteVarIntBuf,
   .image btcdAMD64WriteVarBytesBufBase btcdAMD64WriteVarBytesBuf,
   .image btcdAMD64TxEncodeBase btcdAMD64TxEncode,
   .image btcdAMD64TxEncodeDeferBase btcdAMD64TxEncodeDefer,
   .image btcdAMD64TxEncodeBodyBase btcdAMD64TxEncodeBody,
   .image btcdAMD64WriteOutPointBufBase btcdAMD64WriteOutPointBuf,
   .image btcdAMD64WriteTxInBufBase btcdAMD64WriteTxInBuf,
   .image btcdAMD64WriteTxOutBufBase btcdAMD64WriteTxOutBuf,
   .image btcdAMD64CalcSignatureHashFuncBase btcdAMD64CalcSignatureHashFunc]

/-- The linked SHA methods, type descriptors and interface records
precede the three original zero words of the type assertion cache. -/
def driverImages : List Segment :=
  [.image btcdAMD64TypeAssertBase btcdAMD64TypeAssert,
   .image btcdAMD64ShaResetBase btcdAMD64ShaReset,
   .image btcdAMD64ShaWriteBase btcdAMD64ShaWrite,
   .image btcdAMD64ShaSumBase btcdAMD64ShaSum,
   .image btcdAMD64WriterTypeBase btcdAMD64WriterType,
   .image btcdAMD64ShaDigestTypeBase btcdAMD64ShaDigestType,
   .image btcdAMD64ShaDigestPointerTypeBase btcdAMD64ShaDigestPointerType,
   .image btcdAMD64WriterITabBase btcdAMD64WriterITab,
   .image btcdAMD64HashITabBase btcdAMD64HashITab,
   .image btcdAMD64WriterAssertBase btcdAMD64WriterAssert,
   .field btcdAMD64EmptyAssertCache 0,
   .field (btcdAMD64EmptyAssertCache + 8) 0,
   .field (btcdAMD64EmptyAssertCache + 16) 0]

/-- The channel methods and writer records use the linked addresses.
The field models the global after Go channel initialization. -/
def channelImages : List Segment :=
  [.image btcdAMD64SelectSendBase btcdAMD64SelectSend,
   .image btcdAMD64SelectRecvBase btcdAMD64SelectRecv,
   .image btcdAMD64BinaryWriteBase btcdAMD64BinaryWrite,
   .image btcdAMD64BinaryFastBase btcdAMD64BinaryFast,
   .image btcdAMD64BinaryDataSizeBase btcdAMD64BinaryDataSize,
   .image btcdAMD64PutUint32Base btcdAMD64PutUint32,
   .image btcdAMD64Uint32TypeBase btcdAMD64Uint32Type,
   .image btcdAMD64LittleEndianITabBase btcdAMD64LittleEndianITab,
   .image btcdAMD64BinaryFastUint32Base btcdAMD64BinaryFastUint32,
   .image btcdAMD64BinarySizeUint32Base btcdAMD64BinarySizeUint32,
   .field btcdAMD64BinarySerializer SerializerChannel.channel]

/-- The clear-cache dispatcher and the ECDSA verification primitive
occupy the two measured ranges in address order. -/
def checkImages : List Segment :=
  [.image btcdAMD64ECDSAVerifyBase btcdAMD64ECDSAVerify,
   .image btcdAMD64VerifySigCheckBase btcdAMD64VerifySigCheck]

/-- Merge the new images into the existing mapping without moving any symbol. -/
def verifierSegments : List Segment :=
  List.insertionSort (fun a b => a.start.toNat ≤ b.start.toNat)
    (((channelImages ++ checkImages) ++ DigestLayout.images) ++ ((verifierImages ++
      (verifierExtras ++ (legacyImages ++ (signingImages ++
        (serializerImages ++ driverImages))))) ++ verifierData))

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
    exact Or.inl (List.mem_append_right _ mem)
  · apply all.subset (by decide +kernel)
    intro seg mem
    have seen : seg ∈ verifierSegments := by
      rw [verifierSegments, List.mem_insertionSort, List.mem_append]
      exact Or.inr (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl mem))))
    exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl seen)))

/-- Each additional linked method is mapped, executable and protected from caller writes. -/
theorem verifierCode {a : Word} {bytes : Array (BitVec 8)}
    (ok : Segment.Installed m verifierImages)
    (j : Nat) (idx : verifierImages[j]? = some (.image a bytes)) :
    Loaded live old m a bytes (UserSpan permissions.executable a bytes.size) := by
  have all : verifierImages.all (fun s => decide (0x400000 ≤ s.start.toNat ∧
      s.start.toNat + s.size ≤ 0x800000)) = true := by
    decide +kernel
  have fit : 0x400000 ≤ a.toNat ∧ a.toNat + bytes.size ≤ 0x800000 :=
    of_decide_eq_true (List.all_eq_true.mp all _ (List.mem_iff_getElem?.mpr ⟨j, idx⟩))
  have after : old.toNat + 296 ≤ a.toNat := le_trans (by decide) fit.1
  refine ⟨ok.mapped idx, interval (by omega) ?_, high (by omega) (by omega),
    separate (by decide) (by omega) (.inl after)⟩
  intro x start last
  exact ⟨by omega, fit.1.trans start, last.trans_le fit.2⟩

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

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
