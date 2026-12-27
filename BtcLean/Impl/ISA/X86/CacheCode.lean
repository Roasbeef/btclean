import BtcLean.Impl.ISA.CoreSignatureImages
import BtcLean.Impl.ISA.CoreTaprootImages
import BtcLean.Impl.ISA.SignatureCacheImages
import BtcLean.Impl.ISA.X86.CoreShaService

/-!
  # The functions of Core's caching checker on x86-64

  CachingTransactionSignatureChecker overrides the two functions that verify
  a signature. These functions, their callees and the functions of the base
  class form this list. The methods of the keys and libsecp256k1 are listed
  elsewhere.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.EvalImages

/-- A function that the caching checker runs. -/
inductive CacheCode where
  /-- CachingTransactionSignatureChecker::VerifyECDSASignature. -/
  | ecdsa
  /-- CachingTransactionSignatureChecker::VerifySchnorrSignature. -/
  | schnorr
  /-- SignatureCache::ComputeEntryECDSA. -/
  | ecdsaEntry
  /-- SignatureCache::ComputeEntrySchnorr. -/
  | schnorrEntry
  /-- SignatureCache::Get. -/
  | get
  /-- GenericTransactionSignatureChecker::VerifyECDSASignature. -/
  | ecdsaBase
  /-- GenericTransactionSignatureChecker::VerifySchnorrSignature. -/
  | schnorrBase
  /-- A function that hashes or copies. -/
  | service (k : CoreSha.Service)

namespace CacheCode

/-- The linked address. -/
def base : CacheCode → Word
  | ecdsa => coreAMD64CachingVerifyECDSASignatureBase
  | schnorr => coreAMD64CachingVerifySchnorrSignatureBase
  | ecdsaEntry => coreAMD64ComputeEntryECDSABase
  | schnorrEntry => coreAMD64ComputeEntrySchnorrBase
  | get => coreAMD64SignatureCacheGetBase
  | ecdsaBase => coreAMD64VerifyECDSASignatureBase
  | schnorrBase => coreAMD64VerifySchnorrSignatureBase
  | service k => k.base

/-- The linked bytes. -/
def code : CacheCode → Array (BitVec 8)
  | ecdsa => coreAMD64CachingVerifyECDSASignature
  | schnorr => coreAMD64CachingVerifySchnorrSignature
  | ecdsaEntry => coreAMD64ComputeEntryECDSA
  | schnorrEntry => coreAMD64ComputeEntrySchnorr
  | get => coreAMD64SignatureCacheGet
  | ecdsaBase => coreAMD64VerifyECDSASignature
  | schnorrBase => coreAMD64VerifySchnorrSignature
  | service k => k.code

end CacheCode

end BtcLean.Impl.ISA.X86
