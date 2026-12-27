import BtcLean.Impl.ISA.X86.Chain.Active.MutexLibrary

/-!
  # The lock of Core's block index on x86-64

  The program calls the two functions of the thread library if an entry of its table is not null.
  The loader fills the table.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The address of the lock `cs_main`. -/
abbrev mainLock : Word := 16515520#64

/-- The lock, its functions and the table entry that tells whether there are threads. -/
structure MainLock (p : Permissions) (lib : Library) : Prop where
  /-- The program may read the entry. -/
  threads : Shown (reads p) 8 (16514432#64, 8)
  /-- It never writes this entry. -/
  threadsFixed : Fixed (writes p) (16514432#64, 8)
  /-- The lock. -/
  own : Owned (reads p) (writes p) 8 (mainLock, 40)
  /-- The library has the two functions. -/
  cover : lib.Covers (mutexLibrary p)

end BtcLean.Impl.ISA.X86.Chain
