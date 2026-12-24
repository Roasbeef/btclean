import BtcLean.Impl.ISA.CoreCompactImages
import BtcLean.Impl.ISA.CoreHashImages
import BtcLean.Impl.ISA.CoreSignatureImages
import BtcLean.Impl.ISA.CoreWriterImages
import BtcLean.Impl.ISA.TokenizerImages
import BtcLean.Impl.Btcd.RiscV.Execution

/-!
  # The code reached by the x86-64 signature helper

  EvalChecksig and the functions below it lie at fixed linked addresses.
  The storage functions and secp256k1 follow contracts, so their code is
  not listed. The hash services follow a contract that also asks for
  their code.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages

/-- The linked functions of one signature check. -/
inductive Code where
  /-- EvalChecksig. -/
  | helper
  /-- CScript << vector. -/
  | push
  /-- prevector::insert for one byte. -/
  | insert
  /-- prevector::change_capacity. -/
  | capacity
  /-- FindAndDelete. -/
  | delete
  /-- GetScriptOp. -/
  | read
  /-- CheckSignatureEncoding. -/
  | sigEncoding
  /-- IsValidSignatureEncoding. -/
  | strictDer
  /-- CheckPubKeyEncoding. -/
  | keyEncoding
  /-- CheckECDSASignature. -/
  | checker
  /-- SignatureHash. -/
  | sigHash
  /-- VerifyECDSASignature. -/
  | verifier
  /-- CPubKey::Verify. -/
  | keyVerify
  /-- ecdsa_signature_parse_der_lax. -/
  | laxDer
  /-- CSHA256::CSHA256. -/
  | shaConstruct
  /-- CSHA256::Write. -/
  | shaWrite
  /-- CSHA256::Finalize. -/
  | shaFinalize
  /-- CSHA256::Reset. -/
  | shaReset
  /-- WriteCompactSize. -/
  | count
  /-- The output serializer. -/
  | output

/-- The linked entry. -/
def Code.base : Code → Word
  | .helper => coreAMD64EvalCheckSigBase
  | .push => coreAMD64BuildSignatureScriptBase
  | .insert => coreAMD64PrevectorInsertBase
  | .capacity => coreAMD64PrevectorChangeBase
  | .delete => coreAMD64FindAndDeleteBase
  | .read => coreAMD64GetOpBase
  | .sigEncoding => coreAMD64CheckSignatureEncodingBase
  | .strictDer => coreAMD64IsValidSignatureEncodingBase
  | .keyEncoding => coreAMD64CheckPubKeyEncodingBase
  | .checker => coreAMD64CheckECDSASignatureBase
  | .sigHash => coreAMD64SignatureHashBase
  | .verifier => coreAMD64VerifyECDSASignatureBase
  | .keyVerify => coreAMD64PubKeyVerifyBase
  | .laxDer => coreAMD64ParseDerLaxBase
  | .shaConstruct => coreAMD64Sha256CtorBase
  | .shaWrite => coreAMD64Sha256WriteBase
  | .shaFinalize => coreAMD64Sha256FinalizeBase
  | .shaReset => coreAMD64Sha256ResetBase
  | .count => coreAMD64WriteCompactSizeBase
  | .output => coreAMD64OutputWriterBase

/-- The linked bytes. -/
def Code.image : Code → Array (BitVec 8)
  | .helper => coreAMD64EvalCheckSig
  | .push => coreAMD64BuildSignatureScript
  | .insert => coreAMD64PrevectorInsert
  | .capacity => coreAMD64PrevectorChange
  | .delete => coreAMD64FindAndDelete
  | .read => coreAMD64GetOp
  | .sigEncoding => coreAMD64CheckSignatureEncoding
  | .strictDer => coreAMD64IsValidSignatureEncoding
  | .keyEncoding => coreAMD64CheckPubKeyEncoding
  | .checker => coreAMD64CheckECDSASignature
  | .sigHash => coreAMD64SignatureHash
  | .verifier => coreAMD64VerifyECDSASignature
  | .keyVerify => coreAMD64PubKeyVerify
  | .laxDer => coreAMD64ParseDerLax
  | .shaConstruct => coreAMD64Sha256Ctor
  | .shaWrite => coreAMD64Sha256Write
  | .shaFinalize => coreAMD64Sha256Finalize
  | .shaReset => coreAMD64Sha256Reset
  | .count => coreAMD64WriteCompactSize
  | .output => coreAMD64OutputWriter

end BtcLean.Impl.ISA.X86.CheckSig
