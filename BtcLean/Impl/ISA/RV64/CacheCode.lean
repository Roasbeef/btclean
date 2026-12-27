import BtcLean.Impl.ISA.CoreTaprootImages
import BtcLean.Impl.ISA.RV64.CoreShaService
import BtcLean.Impl.ISA.SignatureCacheImages

/-!
  # The functions of Core's caching checker on RV64

  CachingTransactionSignatureChecker overrides the two functions that verify
  a signature. These functions, their callees and the functions of the base
  class form this list. The methods of the keys and libsecp256k1 are listed
  elsewhere.
-/

namespace BtcLean.Impl.ISA.RV64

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
  | ecdsa => coreRV64CachingVerifyECDSASignatureBase
  | schnorr => coreRV64CachingVerifySchnorrSignatureBase
  | ecdsaEntry => coreRV64ComputeEntryECDSABase
  | schnorrEntry => coreRV64ComputeEntrySchnorrBase
  | get => coreRV64SignatureCacheGetBase
  | ecdsaBase => coreRV64VerifyECDSASignatureBase
  | schnorrBase => coreRV64VerifySchnorrSignatureBase
  | service k => k.base

/-- The linked bytes. -/
def code : CacheCode → Array (BitVec 8)
  | ecdsa => coreRV64CachingVerifyECDSASignature
  | schnorr => coreRV64CachingVerifySchnorrSignature
  | ecdsaEntry => coreRV64ComputeEntryECDSA
  | schnorrEntry => coreRV64ComputeEntrySchnorr
  | get => coreRV64SignatureCacheGet
  | ecdsaBase => coreRV64VerifyECDSASignature
  | schnorrBase => coreRV64VerifySchnorrSignature
  | service k => k.code

end CacheCode

end BtcLean.Impl.ISA.RV64
