import BtcLean.Impl.ISA.BlockImages.BtcdLockAMD64
import BtcLean.Impl.ISA.RV64.Chain.BtcdLock
import BtcLean.Impl.ISA.X86.Chain.Go.Tactic

/-!
  # The lock of btcd's block index on x86-64

  The structure sync.RWMutex has an inner lock, two semaphores and two counters.
  A writer takes the inner lock and subtracts 2^30 from the number of readers.

  Checked claims:
  * `leads_writeLock`: Lock takes a free lock.
  * `leads_writeUnlock`: Unlock makes it free again.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (Given)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain (LockAt)
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory}
  {f : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- `Lock` takes a free lock. -/
theorem leads_writeLock (code : Linked G.p BtcdLockAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 8), (r 0, 24)] [] (G.deep + 48) 0)
    (_spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 8))
    (lock : Owned (reads G.p) (writes G.p) 8 (r 0, 24)) (free : LockAt m (r 0) 0#64 0#64 0#64) :
    Leads G.p G.lib ⟨btcdAMD64WriteLockBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64WriteLockBase, r, f, m, fs⟩ [(r 4 + 8#64, 8), (r 0, 24)] 0 fun _ heap =>
        LockAt heap (r 0) 1#64 0xc0000000#64 0#64) := by
  obtain ⟨state, readers, wait⟩ := free
  xgo_start 40
  xgo_run
  xgo_return
  refine ⟨?_, ?_, ?_⟩ <;> simp only [readMemory] <;> decide

set_option maxRecDepth 65536 in
/-- `Unlock` frees it. -/
theorem leads_writeUnlock (code : Linked G.p BtcdLockAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 8), (r 0, 24)] [] (G.deep + 56) 0)
    (_spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 8))
    (lock : Owned (reads G.p) (writes G.p) 8 (r 0, 24))
    (taken : LockAt m (r 0) 1#64 0xc0000000#64 0#64) :
    Leads G.p G.lib ⟨btcdAMD64WriteUnlockBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64WriteUnlockBase, r, f, m, fs⟩ [(r 4 + 8#64, 8), (r 0, 24)] 0
        fun _ heap => LockAt heap (r 0) 0#64 0#64 0#64) := by
  obtain ⟨state, readers, wait⟩ := taken
  xgo_start 48
  xgo_run
  xgo_return
  refine ⟨?_, ?_, ?_⟩ <;> simp only [readMemory] <;> decide

end BtcLean.Impl.ISA.X86.Chain
