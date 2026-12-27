import BtcLean.Impl.ISA.BlockImages.BtcdLockRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic

/-!
  # The lock of btcd's block index on RV64

  The structure sync.RWMutex has an inner lock, two semaphores and two counters.
  A writer takes the inner lock and subtracts 2^30 from the number of readers.

  Checked claims:
  * `leads_writeLock`: Lock takes a free lock.
  * `leads_writeUnlock`: Unlock makes it free again.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory}

/-- The lock at `a` has these numbers: the state of the inner lock, the number of
readers and the number of readers that a writer waits for. -/
def LockAt (m : Memory) (a s n w : Word) : Prop :=
  readLE m a 4 = s ∧ readLE m (a + 16#64) 4 = n ∧ readLE m (a + 20#64) 4 = w

/-- Changes elsewhere keep the lock. -/
theorem LockAt.same {m' : Memory} {a s n w : Word} (h : LockAt m a s n w)
    (same : Same (a, 24) m m') : LockAt m' a s n w :=
  ⟨(same.read (by region)).trans h.1, (same.read (by region)).trans h.2.1,
    (same.read (by region)).trans h.2.2⟩

set_option maxRecDepth 65536 in
/-- `Lock` takes a free lock. -/
theorem leads_writeLock (code : Linked G.p BtcdLockRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 8), (r 10, 24)] [] (G.deep + 32) 0)
    (_spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 8))
    (lock : Owned G.p.readable G.p.writable 4 (r 10, 24)) (free : LockAt m (r 10) 0#64 0#64 0#64) :
    Leads G.p G.lib ⟨btcdRV64WriteLockBase, r, m⟩
      (Returned G ⟨btcdRV64WriteLockBase, r, m⟩ [(r 2 + 8#64, 8), (r 10, 24)] 0 fun _ heap =>
        LockAt heap (r 10) 1#64 0xc0000000#64 0#64) := by
  obtain ⟨state, readers, wait⟩ := free
  go_start 32
  go_run
  go_return
  refine ⟨?_, ?_, ?_⟩ <;> simp only [readMemory] <;> decide

set_option maxRecDepth 65536 in
/-- `Unlock` frees it. -/
theorem leads_writeUnlock (code : Linked G.p BtcdLockRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 8), (r 10, 24)] [] (G.deep + 48) 0)
    (_spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 8))
    (lock : Owned G.p.readable G.p.writable 4 (r 10, 24))
    (taken : LockAt m (r 10) 1#64 0xc0000000#64 0#64) :
    Leads G.p G.lib ⟨btcdRV64WriteUnlockBase, r, m⟩
      (Returned G ⟨btcdRV64WriteUnlockBase, r, m⟩ [(r 2 + 8#64, 8), (r 10, 24)] 0 fun _ heap =>
        LockAt heap (r 10) 0#64 0#64 0#64) := by
  obtain ⟨state, readers, wait⟩ := taken
  go_start 48
  go_run
  go_return
  refine ⟨?_, ?_, ?_⟩ <;> simp only [readMemory] <;> decide

end BtcLean.Impl.ISA.RV64.Chain
