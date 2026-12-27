import BtcLean.Impl.ISA.BlockImages.BtcdIndexAMD64
import BtcLean.Impl.ISA.X86.Chain.BtcdLock
import BtcLean.Impl.ISA.X86.Chain.Go.IndexLibrary
import BtcLean.Impl.ISA.X86.Chain.Go.Midway
import BtcLean.Impl.ISA.X86.Chain.Go.PoolCall

/-!
  # The state of btcd's flushToDB with the lock on x86-64

  The function flushToDB has several ends. All of them start in a state of this
  kind. The registers `u` are those at the entry of the function.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given IndexView Now Pool)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain (LockAt)
open Wide Go

/-- The ranges that `flushToDB` writes itself. -/
abbrev flushRanges (u : Nat → Word) : List (Word × Nat) :=
  [(u 4 + 18446744073709551456#64, 160), (u 4 + 8#64, 8), (u 0 + 24#64, 24), (u 0 + 56#64, 8)]

/-- The ranges that calls leave alone. They include the return address. -/
abbrev flushHeld (u : Nat → Word) : List (Word × Nat) :=
  [(u 4 + 18446744073709551456#64, 160), (u 4 + 8#64, 8), (u 0 + 24#64, 24), (u 0 + 56#64, 8),
    (u 4, 8)]

/-- The function has the lock. The set of new nodes is at `d` and has the keys
`K`. The rest of the function may cost `e`. -/
structure FlushState (G : Program) (V : IndexView) (S : Given) (u : Nat → Word) (start : Memory)
    (hs : List (Word × Nat)) (d : Word) (K : Finset Word) (e : Nat) (r : Nat → Word) (m : Memory) :
    Prop where
  /-- The state at the entry. -/
  ready : Ready G S u start [(u 4 + 8#64, 8), (u 0 + 24#64, 24), (u 0 + 56#64, 8)] []
    (G.deep + 56 + 160) (3 * G.fee)
  /-- The frame, the saved registers and the return address. -/
  mid : Midway G 152 u start r m
  /-- The function is running. -/
  now : Now G.base S ⟨u 4, (u 4 + 8#64, 8) :: (u 0 + 24#64, 24) :: (u 0 + 56#64, 8) :: hs,
    3 * G.fee, start⟩ (u 4 + 18446744073709551456#64) (G.deep + 56) (flushRanges u) (flushHeld u)
    [] e m
  /-- It owns the ranges of the set. -/
  pool : Pool G.base S ⟨u 4, (u 4 + 8#64, 8) :: (u 0 + 24#64, 24) :: (u 0 + 56#64, 8) :: hs,
    3 * G.fee, start⟩ (u 4 + 18446744073709551456#64) (flushHeld u) hs m
  /-- The set. -/
  marks : V.marks m d hs K
  /-- The index points to it. -/
  set : readLE m (u 0 + 56#64) 8 = d
  /-- The lock. -/
  taken : LockAt m (u 0 + 24#64) 1#64 0xc0000000#64 0#64
  /-- The argument. -/
  arg : readLE m (u 4 + 8#64) 8 = u 0
  /-- The address of the lock. -/
  spot : readLE m (u 4 + 18446744073709551600#64) 8 = u 0 + 24#64
  /-- The lock is loaded. -/
  locks : Linked G.p BtcdLockAMD64.image m
  /-- The function is loaded. -/
  code : Linked G.p BtcdIndexAMD64.image m
  /-- The spill area. -/
  spill : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 8)
  /-- The lock may be written. -/
  lock : Owned (reads G.p) (writes G.p) 8 (u 0 + 24#64, 24)
  /-- The pointer to the set may be written. -/
  dirty : Owned (reads G.p) (writes G.p) 8 (u 0 + 56#64, 8)

end BtcLean.Impl.ISA.X86.Chain
