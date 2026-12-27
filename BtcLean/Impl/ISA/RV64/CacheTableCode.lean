import BtcLean.Impl.ISA.RV64.CoreShaService
import BtcLean.Impl.ISA.SignatureCacheImages

/-!
  # The code of Core's signature cache on RV64

  A lookup and a new entry run these functions. The two atomic operations and
  memcmp are entered through their PLT stubs. The lock functions have no stub,
  because the code reads their addresses from the global offset table.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.EvalImages

/-- A function of the signature cache. -/
inductive CacheTableCode where
  /-- SignatureCache::Get. -/
  | get
  /-- SignatureCache::Set. -/
  | set
  /-- CuckooCache::cache::insert. -/
  | insert
  /-- CuckooCache::cache::epoch_check. -/
  | epochCheck
  /-- The stub of the atomic OR of a byte. -/
  | fetchOr
  /-- The stub of the atomic AND of a byte. -/
  | fetchAnd
  /-- The stub of memcmp. -/
  | compare

namespace CacheTableCode

/-- The linked address. -/
def base : CacheTableCode → Word
  | get => coreRV64SignatureCacheGetBase
  | set => coreRV64SignatureCacheSetBase
  | insert => coreRV64CuckooInsertBase
  | epochCheck => coreRV64CuckooEpochCheckBase
  | fetchOr => coreRV64AtomicFetchOrPLTBase
  | fetchAnd => coreRV64AtomicFetchAndPLTBase
  | compare => SpendImages.coreRV64MemcmpPLTBase

/-- The linked bytes. -/
def code : CacheTableCode → Array (BitVec 8)
  | get => coreRV64SignatureCacheGet
  | set => coreRV64SignatureCacheSet
  | insert => coreRV64CuckooInsert
  | epochCheck => coreRV64CuckooEpochCheck
  | fetchOr => coreRV64AtomicFetchOrPLT
  | fetchAnd => coreRV64AtomicFetchAndPLT
  | compare => SpendImages.coreRV64MemcmpPLT

end CacheTableCode

end BtcLean.Impl.ISA.RV64
