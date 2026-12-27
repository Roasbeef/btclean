import BtcLean.Impl.ISA.RV64.CheckSchnorrCached
import BtcLean.Impl.ISA.RV64.SchnorrAnswer

/-!
  # The class of the checker in a call of RV64 CheckSchnorrSignature

  The virtual table names the function that verifies a signature. The generic
  class verifies each signature. The caching class asks the signature cache
  first. The proof of a caller can use the contract of the lookup, or the
  contract of the whole verifier.
-/

namespace BtcLean.Impl.ISA.RV64.CheckSchnorr

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Script (SignatureCache)
open Core (CacheSeat SchnorrPlaces)

/-- The class of the checker. -/
inductive Class (p : Permissions) (lib : Library) (sp cell : Word) (m : Memory)
    (P : SchnorrPlaces) (seen : Option SignatureCache) : Prop where
  /-- The generic class has no cache. -/
  | generic (none : seen = none)
      (method : readLE m (P.table + 56#64) 8 = coreRV64VerifySchnorrSignatureBase)
  /-- The caching class with the cache at `seat`. -/
  | caching (cache : SignatureCache) (seat : CacheSeat) (some : seen = some cache)
      (quiet : P.idle = seat.idle)
      (method : readLE m (P.table + 56#64) 8 = coreRV64CachingVerifySchnorrSignatureBase)
      (cached : Cached p lib sp cell m P seat cache)
  /-- The caching class whose verifier gives the verdict of BIP340. The caller
  does not see the entries of the cache at `place`. -/
  | answered (place : Word) (cache : SignatureCache) (none : seen = none) (quiet : P.idle = [])
      (method : readLE m (P.table + 56#64) 8 = coreRV64CachingVerifySchnorrSignatureBase)
      (cover : lib.Covers (CacheVerifySchnorr.schnorrAnswers p place cache))
      (refers : Refers p sp cell m P (.salts place) cache)

end BtcLean.Impl.ISA.RV64.CheckSchnorr
