import BtcLean.Impl.ISA.SignatureCacheImages
import BtcLean.Impl.ISA.X86.CoreShaService

/-!
  # The code of Core's signature cache on x86-64

  A lookup and a new entry run these functions. The lock functions belong to
  the C library, and the code enters them through their PLT stubs.
-/

namespace BtcLean.Impl.ISA.X86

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
  /-- The stub of pthread_rwlock_rdlock. -/
  | readLock
  /-- The stub of pthread_rwlock_wrlock. -/
  | writeLock
  /-- The stub of pthread_rwlock_unlock. -/
  | unlock

namespace CacheTableCode

/-- The linked address. -/
def base : CacheTableCode → Word
  | get => coreAMD64SignatureCacheGetBase
  | set => coreAMD64SignatureCacheSetBase
  | insert => coreAMD64CuckooInsertBase
  | epochCheck => coreAMD64CuckooEpochCheckBase
  | readLock => coreAMD64ReadLockPLTBase
  | writeLock => coreAMD64WriteLockPLTBase
  | unlock => coreAMD64UnlockPLTBase

/-- The linked bytes. -/
def code : CacheTableCode → Array (BitVec 8)
  | get => coreAMD64SignatureCacheGet
  | set => coreAMD64SignatureCacheSet
  | insert => coreAMD64CuckooInsert
  | epochCheck => coreAMD64CuckooEpochCheck
  | readLock => coreAMD64ReadLockPLT
  | writeLock => coreAMD64WriteLockPLT
  | unlock => coreAMD64UnlockPLT

end CacheTableCode

end BtcLean.Impl.ISA.X86
