import BtcLean.Impl.ISA.BlockImages.BtcdIndexRV64
import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdLock
import BtcLean.Impl.ISA.RV64.Chain.Go.IndexLibrary
import BtcLean.Impl.ISA.RV64.Chain.Go.Pool

/-!
  # The state of btcd's flushToDB with the lock

  The function flushToDB has several ends. All of them start in a state of this
  kind. The registers `u` are those at the entry of the function.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The ranges that `flushToDB` writes itself. -/
abbrev flushRanges (u : Nat → Word) : List (Word × Nat) :=
  [(u 2 + 18446744073709551464#64, 152), (u 2 + 8#64, 8), (u 10 + 24#64, 24), (u 10 + 56#64, 8)]

/-- The function has the lock. The set of new nodes is at `d` and has the keys
`K`. The rest of the function may cost `e`. -/
structure FlushState (G : Program) (V : IndexView) (S : Given) (u : Nat → Word) (start : Memory)
    (hs : List (Word × Nat)) (d : Word) (K : Finset Word) (e : Nat) (r : Nat → Word) (m : Memory) :
    Prop where
  /-- The function is running. -/
  now : Now G S ⟨u 2, (u 2 + 8#64, 8) :: (u 10 + 24#64, 24) :: (u 10 + 56#64, 8) :: hs, 3 * G.fee,
    start⟩ (u 2 + 18446744073709551464#64) (G.deep + 48) (flushRanges u) (flushRanges u) [] e m
  /-- It owns the ranges of the set. -/
  pool : Pool G S ⟨u 2, (u 2 + 8#64, 8) :: (u 10 + 24#64, 24) :: (u 10 + 56#64, 8) :: hs,
    3 * G.fee, start⟩ (u 2 + 18446744073709551464#64) (flushRanges u) hs m
  /-- The set. -/
  marks : V.marks m d hs K
  /-- The index points to it. -/
  set : readLE m (u 10 + 56#64) 8 = d
  /-- The lock. -/
  taken : LockAt m (u 10 + 24#64) 1#64 0xc0000000#64 0#64
  /-- The return address. -/
  back : readLE m (u 2 + 18446744073709551464#64) 8 = u 1
  /-- The argument. -/
  arg : readLE m (u 2 + 8#64) 8 = u 10
  /-- The address of the lock. -/
  spot : readLE m (u 2 + 18446744073709551608#64) 8 = u 10 + 24#64
  /-- The jumps are loaded. -/
  jumps : Linked G.p BtcdJumpsRV64.image m
  /-- The lock is loaded. -/
  locks : Linked G.p BtcdLockRV64.image m
  /-- The function is loaded. -/
  code : Linked G.p BtcdIndexRV64.image m
  /-- The stack pointer. -/
  top : r 2 = u 2 + 18446744073709551464#64
  /-- The goroutine. -/
  thread : r 27 = G.thread
  /-- It is the one of the caller. -/
  thread' : u 27 = G.thread
  /-- The return address is even. -/
  link : (u 1).toNat % 2 = 0
  /-- The frame. -/
  frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551464#64, 152)
  /-- The spill area. -/
  spill : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 8)
  /-- The lock may be written. -/
  lock : Owned G.p.readable G.p.writable 8 (u 10 + 24#64, 24)
  /-- The pointer to the set may be written. -/
  dirty : Owned G.p.readable G.p.writable 8 (u 10 + 56#64, 8)
  /-- The frame meets no other range. -/
  away : Away (u 2 + 18446744073709551464#64, 152)
    [(u 2 + 8#64, 8), (u 10 + 24#64, 24), (u 10 + 56#64, 8)]
  /-- The spill area does not meet the index. -/
  away' : Away (u 2 + 8#64, 8) [(u 10 + 24#64, 24), (u 10 + 56#64, 8)]

end BtcLean.Impl.ISA.RV64.Chain
