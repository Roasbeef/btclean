import BtcLean.Impl.Btcd.RiscV.Machine

/-!
  # The loaded addresses of the lock functions

  The dynamic linker writes the addresses of the lock functions into the
  global offset table. libstdc++ also reads the address of a function of the
  thread library there and skips the lock if this address is zero.
-/

namespace BtcLean.Impl.ISA.Core

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The addresses in the global offset table. -/
structure CacheImports where
  /-- pthread_rwlock_rdlock. -/
  read : Word := 0
  /-- pthread_rwlock_wrlock. -/
  write : Word := 0
  /-- pthread_rwlock_unlock. -/
  unlock : Word := 0
  /-- `__pthread_key_create`, which is zero in a program without threads. -/
  threads : Word := 0

end BtcLean.Impl.ISA.Core
