import BtcLean.Impl.ISA.CoreCompactImages
import BtcLean.Impl.ISA.CoreHashImages
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.CoreSignatureImages
import BtcLean.Impl.ISA.CoreWriterImages
import BtcLean.Impl.ISA.TokenizerImages
import BtcLean.Impl.Btcd.RiscV.Execution

/-!
  # The code reached by the RV64 signature helper of Core

  EvalChecksig and the functions below it lie at fixed linked addresses.
  The storage functions and secp256k1 follow contracts, so their code is
  not listed. The hash services follow a contract that also asks for
  their code.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

/-- The linked functions of one signature check. -/
inductive Code where
  /-- EvalChecksig. -/
  | helper
  /-- CScript::operator<< for a byte vector. -/
  | push
  /-- prevector::insert for a byte range. -/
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
  /-- GenericTransactionSignatureChecker::CheckECDSASignature. -/
  | checker
  /-- SignatureHash. -/
  | sigHash
  /-- VerifyECDSASignature. -/
  | verifier
  /-- CPubKey::Verify. -/
  | keyVerify
  /-- ecdsa_signature_parse_der_lax. -/
  | laxDer
  /-- The CSHA256 constructor. -/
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
  /-- The linked jump to memcpy. -/
  | copy
  /-- The linked jump to memset. -/
  | fill

/-- The linked entry. -/
def Code.base : Code → Word
  | .helper => coreRV64EvalCheckSigBase
  | .push => coreRV64BuildSignatureScriptBase
  | .insert => coreRV64PrevectorInsertBase
  | .capacity => coreRV64PrevectorChangeBase
  | .delete => coreRV64FindAndDeleteBase
  | .read => coreRV64GetOpBase
  | .sigEncoding => coreRV64CheckSignatureEncodingBase
  | .strictDer => coreRV64IsValidSignatureEncodingBase
  | .keyEncoding => coreRV64CheckPubKeyEncodingBase
  | .checker => coreRV64CheckECDSASignatureBase
  | .sigHash => coreRV64SignatureHashBase
  | .verifier => coreRV64VerifyECDSASignatureBase
  | .keyVerify => coreRV64PubKeyVerifyBase
  | .laxDer => coreRV64ParseDerLaxBase
  | .shaConstruct => coreRV64Sha256CtorBase
  | .shaWrite => coreRV64Sha256WriteBase
  | .shaFinalize => coreRV64Sha256FinalizeBase
  | .shaReset => coreRV64Sha256ResetBase
  | .count => coreRV64WriteCompactSizeBase
  | .output => coreRV64OutputWriterBase
  | .copy => coreRV64MemcpyPLTBase
  | .fill => coreRV64MemsetPLTBase

/-- The linked bytes. -/
def Code.image : Code → Array (BitVec 8)
  | .helper => coreRV64EvalCheckSig
  | .push => coreRV64BuildSignatureScript
  | .insert => coreRV64PrevectorInsert
  | .capacity => coreRV64PrevectorChange
  | .delete => coreRV64FindAndDelete
  | .read => coreRV64GetOp
  | .sigEncoding => coreRV64CheckSignatureEncoding
  | .strictDer => coreRV64IsValidSignatureEncoding
  | .keyEncoding => coreRV64CheckPubKeyEncoding
  | .checker => coreRV64CheckECDSASignature
  | .sigHash => coreRV64SignatureHash
  | .verifier => coreRV64VerifyECDSASignature
  | .keyVerify => coreRV64PubKeyVerify
  | .laxDer => coreRV64ParseDerLax
  | .shaConstruct => coreRV64Sha256Ctor
  | .shaWrite => coreRV64Sha256Write
  | .shaFinalize => coreRV64Sha256Finalize
  | .shaReset => coreRV64Sha256Reset
  | .count => coreRV64WriteCompactSize
  | .output => coreRV64OutputWriter
  | .copy => coreRV64MemcpyPLT
  | .fill => coreRV64MemsetPLT

end BtcLean.Impl.ISA.RV64.CoreSpend
