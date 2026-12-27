import BtcLean.Impl.ISA.LibraryCovers
import BtcLean.Impl.ISA.X86.CacheGet
import BtcLean.Impl.ISA.X86.CacheVerifyHeld
import BtcLean.Impl.ISA.X86.CheckSchnorrRefers

/-!
  # The signature cache in a call of x86-64 CheckSchnorrSignature

  The checker of the caching class needs its code, the lookup and the cache
  at the call. The output cache of the interpreter misses them.
-/

namespace BtcLean.Impl.ISA.X86.CheckSchnorr

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script (SignatureCache)
open Core (CacheSeat SchnorrPlaces outputCache)

/-- The checker and its signature cache at the call. The stack guard is at
`guard`. -/
structure Cached (p : Permissions) (lib : Library) (sp guard : Word) (m : Memory)
    (P : SchnorrPlaces) (seat : CacheSeat) (cache : SignatureCache) : Prop where
  /-- The code and the salts. -/
  refers : Refers p sp guard m P seat cache
  /-- The library includes the lookup in this cache. -/
  lookup : lib.Covers (CacheGet.library p seat cache.known)
  /-- The checker and its cache. -/
  held : CacheVerify.Held p block sp guard P.this seat cache m
  /-- The output cache misses the entries. -/
  outputTable : ∀ r ∈ seat.table, Clear (outputCache P.exec) r.1 r.2

end BtcLean.Impl.ISA.X86.CheckSchnorr
