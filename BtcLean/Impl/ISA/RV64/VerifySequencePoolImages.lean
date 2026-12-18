import BtcLean.Impl.ISA.CoreStackImages
import BtcLean.Impl.ISA.CoreHashImages
import BtcLean.Impl.ISA.CoreSignatureImages
import BtcLean.Impl.ISA.CoreCompactImages
import BtcLean.Impl.ISA.CoreWriterImages
import BtcLean.Impl.ISA.RV64.VerifyPairExampleMemory
import BtcLean.Impl.ISA.RV64.EvalPayloadSequenceRuntime

/-!
  # Linked executable images for RV64 Core sequence verification

  The interpreter, verifier, hash helpers and service entries share
  the same permission map. The pool uses separate data permissions.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySequencePool

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages

/-- Each constructor binds a linked entry to the corresponding code bytes. -/
inductive Images : Word → Array (BitVec 8) → Prop where
  | memcmp : Images coreRV64MemcmpPLTBase coreRV64MemcmpPLT
  | prevectorInsert : Images coreRV64PrevectorInsertBase coreRV64PrevectorInsert
  | prevectorChange : Images coreRV64PrevectorChangeBase coreRV64PrevectorChange
  | malloc : Images coreRV64MallocPLTBase coreRV64MallocPLT
  | free : Images coreRV64FreePLTBase coreRV64FreePLT
  | buildSignature : Images coreRV64BuildSignatureScriptBase coreRV64BuildSignatureScript
  | findAndDelete : Images coreRV64FindAndDeleteBase coreRV64FindAndDelete
  | signatureEncoding : Images coreRV64CheckSignatureEncodingBase coreRV64CheckSignatureEncoding
  | keyEncoding : Images coreRV64CheckPubKeyEncodingBase coreRV64CheckPubKeyEncoding
  | pubKeyVerify : Images coreRV64PubKeyVerifyBase coreRV64PubKeyVerify
  | parseDerLax : Images coreRV64ParseDerLaxBase coreRV64ParseDerLax
  | secpPubKeyParse : Images coreRV64SecpPubKeyParseBase coreRV64SecpPubKeyParse
  | secpParseCompact : Images coreRV64SecpParseCompactBase coreRV64SecpParseCompact
  | secpNormalize : Images coreRV64SecpSignatureNormalizeBase coreRV64SecpSignatureNormalize
  | secpVerify : Images coreRV64SecpVerifyBase coreRV64SecpVerify
  | writeCompactSize : Images coreRV64WriteCompactSizeBase coreRV64WriteCompactSize
  | outputWriter : Images coreRV64OutputWriterBase coreRV64OutputWriter
  | sha256Reset : Images coreRV64Sha256ResetBase coreRV64Sha256Reset
  | signatureHash : Images coreRV64SignatureHashBase coreRV64SignatureHash
  | checkECDSA : Images coreRV64CheckECDSASignatureBase coreRV64CheckECDSASignature
  | checkSig : Images coreRV64EvalCheckSigBase coreRV64EvalCheckSig
  | popStack : Images coreRV64PopStackBase coreRV64PopStack
  | memset : Images coreRV64MemsetPLTBase coreRV64MemsetPLT
  | memmove : Images coreRV64MemmovePLTBase coreRV64MemmovePLT
  | copy : Images coreRV64StackCopyBase coreRV64StackCopy
  | eval : Images coreRV64EvalScriptBase coreRV64EvalScript
  | verify : Images coreRV64VerifyScriptBase coreRV64VerifyScript
  | hash : Images coreRV64IsPayToScriptHashBase coreRV64IsPayToScriptHash
  | reader : Images coreRV64GetOpBase coreRV64GetOp
  | witness : Images coreRV64IsWitnessProgramBase coreRV64IsWitnessProgram
  | ripemd160Ctor : Images coreRV64Ripemd160CtorBase coreRV64Ripemd160Ctor
  | ripemd160Write : Images coreRV64Ripemd160WriteBase coreRV64Ripemd160Write
  | ripemd160Finalize : Images coreRV64Ripemd160FinalizeBase coreRV64Ripemd160Finalize
  | sha256Ctor : Images coreRV64Sha256CtorBase coreRV64Sha256Ctor
  | sha256Write : Images coreRV64Sha256WriteBase coreRV64Sha256Write
  | sha256Finalize : Images coreRV64Sha256FinalizeBase coreRV64Sha256Finalize
  | delete : Images coreRV64SizedDeleteBase coreRV64SizedDelete
  | guard : Images coreRV64GuardAcquireBase coreRV64GuardAcquire
  | allocate : Images coreRV64OperatorNewBase coreRV64OperatorNew
  | memcpy : Images coreRV64MemcpyPLTBase coreRV64MemcpyPLT
  | strict : Images coreRV64IsValidSignatureEncodingBase coreRV64IsValidSignatureEncoding

end BtcLean.Impl.ISA.RV64.VerifySequencePool
