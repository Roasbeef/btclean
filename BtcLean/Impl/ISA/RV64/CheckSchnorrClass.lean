import BtcLean.Impl.ISA.RV64.CheckSchnorrCached

/-!
  # The class of the checker in a call of RV64 CheckSchnorrSignature

  The virtual table names the function that verifies a signature. The generic
  class verifies each signature. The caching class asks the signature cache
  first.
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

end BtcLean.Impl.ISA.RV64.CheckSchnorr
