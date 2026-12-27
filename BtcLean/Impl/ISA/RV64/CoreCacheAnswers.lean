import BtcLean.Impl.ISA.Core.CacheLoader
import BtcLean.Impl.ISA.RV64.CacheGet
import BtcLean.Impl.ISA.RV64.CoreScriptHashLoadedLayout
import BtcLean.Impl.ISA.RV64.EcdsaAnswer
import BtcLean.Impl.ISA.RV64.SchnorrAnswer

/-!
  # What the outside functions do for a loaded checker

  The loaded checker has a signature cache or none. The caller's judgment uses
  the entries of a cache or none. Three combinations are proved:

  * The checker has no cache.
  * The checker has a cache and stores no new entries. The library answers the
    lookups. The judgment is the one for the entries in the cache.
  * The checker has a cache and may store new entries. The library answers the
    calls of the two verifiers of the caching checker. The judgment is the one
    without a cache.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded

open BtcLean.Impl.ISA.Core (LoadedCache)
open BtcLean.Impl.ISA.Core.CacheLoader (seat)
open BtcLean.Script (SignatureCache)
open CoreSpend (Data ecdsaAnswers)
open CacheVerifySchnorr (schnorrAnswers)

/-- The library has what a checker with the first cache calls. The judgment uses
the entries of the second one. -/
inductive Answers (H : Heap (Data permissions)) (lib : Library) :
    Option LoadedCache → Option SignatureCache → Prop where
  /-- No cache. -/
  | generic : Answers H lib none none
  /-- A cache that the checker only reads. -/
  | lookup (cache : SignatureCache)
      (cover : lib.Covers (CacheGet.library permissions seat cache.known)) :
      Answers H lib (some ⟨cache, false⟩) (some cache)
  /-- A cache whose verifiers give the verdict of the consensus rule. -/
  | verifiers (one : LoadedCache)
      (ecdsa : lib.Covers (ecdsaAnswers permissions H seat.place one.cache))
      (schnorr : lib.Covers (schnorrAnswers permissions seat.place one.cache)) :
      Answers H lib (some one) none

end BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded
