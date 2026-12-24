import BtcLean.Impl.ISA.X86.DoubleHashNeeds
import BtcLean.Impl.ISA.X86.OpCheckSigNeeds

/-!
  # The linked image of btcd's CHECKSIG opcode on x86-64

  This lists the code and the constants that the opcode and all its callees
  use, from the opcode to the double hash of the transaction. The code of the
  library functions is in the list because a CALL enters it.
-/

namespace BtcLean.Impl.ISA.X86.OpCheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

/-- The code of the opcode and of the signature check, without the double
hash. -/
def texts : List (Word × Array (BitVec 8)) :=
  [(btcdAMD64OpcodeCheckSigBase, btcdAMD64OpcodeCheckSig),
    (btcdAMD64NipNBase, btcdAMD64NipN),
    (btcdAMD64NewBaseSigVerifierBase, btcdAMD64NewBaseSigVerifier),
    (btcdAMD64ParseBaseSigVerifierBase, btcdAMD64ParseBaseSigVerifier),
    (btcdAMD64ParseBaseSigAndPubkeyBase, btcdAMD64ParseBaseSigAndPubkey),
    (btcdAMD64CheckSignatureEncodingBase, btcdAMD64CheckSignatureEncoding),
    (btcdAMD64CheckPubKeyEncodingBase, btcdAMD64CheckPubKeyEncoding),
    (btcdAMD64ECDSAPubKeyParsesBase, btcdAMD64ECDSAPubKeyParses),
    (btcdAMD64ECDSASignatureParsesBase, btcdAMD64ECDSASignatureParses),
    (btcdAMD64ConvTBase, btcdAMD64ConvT),
    (btcdAMD64SigVerifierVerifyBase, btcdAMD64SigVerifierVerify),
    (btcdAMD64BaseSigVerifierVerifyBase, btcdAMD64BaseSigVerifierVerify),
    (btcdAMD64RemoveSignatureBase, btcdAMD64RemoveSignature),
    (btcdAMD64PushEncodingBase, btcdAMD64PushEncoding),
    (btcdAMD64FindAndDeleteBase, btcdAMD64FindAndDelete),
    (btcdAMD64ScriptOpEndBase, btcdAMD64ScriptOpEnd),
    (btcdAMD64MemEqualBase, btcdAMD64MemEqual),
    (btcdAMD64MemEqualBodyBase, btcdAMD64MemEqualBody),
    (btcdAMD64MemmoveBase, btcdAMD64Memmove),
    (btcdAMD64CalcSignatureHashBase, btcdAMD64CalcSignatureHash),
    (btcdAMD64RemoveOpcodeRawBase, btcdAMD64RemoveOpcodeRaw),
    (btcdAMD64NextBase, btcdAMD64Next),
    (btcdAMD64ShallowCopyTxBase, btcdAMD64ShallowCopyTx),
    (btcdAMD64CheckSignatureBase, btcdAMD64CheckSignature),
    (btcdAMD64VerifySigCheckBase, btcdAMD64VerifySigCheck),
    (btcdAMD64ECDSAVerifyBase, btcdAMD64ECDSAVerify),
    (btcdAMD64ErrorsAsBase, btcdAMD64ErrorsAs)]

/-- The type descriptors and the error value of the signature check. -/
def tables : List (Word × Array (BitVec 8)) :=
  [(GoType.hash.base, GoType.hash.image),
    (GoType.one.base, GoType.one.image),
    (btcdAMD64ScriptErrorTypeBase, btcdAMD64ScriptErrorType),
    (btcdAMD64ScriptErrorPointerTypeBase, btcdAMD64ScriptErrorPointerType),
    (btcdAMD64ErrECDSAParseBase, btcdAMD64ErrECDSAParse),
    (GoElement.byte.base, GoElement.byte.image),
    (GoElement.inputPointer.base, GoElement.inputPointer.image),
    (GoElement.outputPointer.base, GoElement.outputPointer.image),
    (GoElement.input.base, GoElement.input.image),
    (GoElement.output.base, GoElement.output.image)]

/-- The code and the constants are loaded. -/
structure Image (p : Permissions) (I : Word → Prop) (start : Memory) : Prop where
  /-- Every address with a permission is a user address. -/
  user : Canonical p
  /-- The code of the signature check. -/
  code : ∀ t ∈ texts, Linked p I start t
  /-- The code of DoubleHashRaw. -/
  driver : ∀ t ∈ HashDriver.texts, Linked p I start t
  /-- The code of the wire writers. -/
  writers : ∀ t ∈ Wire.texts, Linked p I start t
  /-- The code around the wire writers. -/
  lenders : ∀ t ∈ Wire.lendTexts, Linked p I start t
  /-- The code of the signing closure and of binary.Write. -/
  tags : ∀ t ∈ Wire.tagTexts, Linked p I start t
  /-- The constants of the signature check. -/
  data : ∀ t ∈ tables, Constant p I start t
  /-- The constants of DoubleHashRaw. -/
  types : ∀ t ∈ HashDriver.constants, Constant p I start t
  /-- The constants of binary.Write. -/
  orders : ∀ t ∈ Wire.tagTables, Constant p I start t
  /-- The opcode tables and the write barrier flag. -/
  opcodes : Opcodes p I start
  /-- The variable that holds the channel of small buffers. -/
  cell : Span (fun x => p.readable x ∧ I x) btcdAMD64BinarySerializer 8

end BtcLean.Impl.ISA.X86.OpCheckSig
