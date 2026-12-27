import BtcLean.Impl.ISA.RV64.Stub
import BtcLean.Impl.ISA.SigCacheCallImages
import BtcLean.Impl.ISA.SigCacheImages
import BtcLean.Impl.ISA.StackImages

/-!
  # The linked code behind btcd's signature cache on RV64

  Exists and Add call the runtime through trampolines of the linker. This
  module lists the code that each method runs or calls.

  Checked claims:
  * Each trampoline leads to its function.
-/

namespace BtcLean.Impl.ISA.RV64.SigCache

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.SpendImages

/-- The trampoline to the function that waits for the lock. -/
abbrev waitJump : Word × Array (BitVec 8) :=
  (btcdRV64SemacquireReadTrampolineBase, btcdRV64SemacquireReadTrampoline)

/-- The trampoline to the slow path of the release after reading. -/
abbrev wakeJump : Word × Array (BitVec 8) :=
  (btcdRV64ReadUnlockSlowTrampolineBase, btcdRV64ReadUnlockSlowTrampoline)

/-- The trampoline to the lookup in the map. -/
abbrev findJump : Word × Array (BitVec 8) :=
  (btcdRV64MapAccess2TrampolineBase, btcdRV64MapAccess2Trampoline)

/-- The trampoline to the lock for writing. -/
abbrev lockJump : Word × Array (BitVec 8) :=
  (btcdRV64RWMutexLockTrampolineBase, btcdRV64RWMutexLockTrampoline)

/-- The trampoline to the release after writing. -/
abbrev unlockJump : Word × Array (BitVec 8) :=
  (btcdRV64RWMutexUnlockTrampolineBase, btcdRV64RWMutexUnlockTrampoline)

/-- The trampoline to the start of an iteration. -/
abbrev nextJump : Word × Array (BitVec 8) :=
  (btcdRV64MapIterStartTrampolineBase, btcdRV64MapIterStartTrampoline)

/-- The trampoline to the deletion of a key. -/
abbrev deleteJump : Word × Array (BitVec 8) :=
  (btcdRV64MapDeleteTrampolineBase, btcdRV64MapDeleteTrampoline)

/-- The trampoline to the assignment. -/
abbrev assignJump : Word × Array (BitVec 8) :=
  (btcdRV64MapAssignTrampolineBase, btcdRV64MapAssignTrampoline)

/-- The trampoline to the write barrier for a whole value. -/
abbrev barrierJump : Word × Array (BitVec 8) :=
  (btcdRV64BarrierMoveTrampolineBase, btcdRV64BarrierMoveTrampoline)

/-- The code that Exists runs or calls. -/
def existsCodes : List (Word × Array (BitVec 8)) :=
  [(btcdRV64SigCacheExistsBase, btcdRV64SigCacheExists), waitJump, wakeJump, findJump,
    (btcdRV64SemacquireReadBase, btcdRV64SemacquireRead),
    (btcdRV64ReadUnlockSlowBase, btcdRV64ReadUnlockSlow),
    (btcdRV64MapAccess2Base, btcdRV64MapAccess2),
    (btcdRV64MemEqualTrampolineBase, btcdRV64MemEqualTrampoline),
    (btcdRV64MemEqualBase, btcdRV64MemEqual)]

/-- The code that Add runs or calls. -/
def addCodes : List (Word × Array (BitVec 8)) :=
  [(btcdRV64SigCacheAddBase, btcdRV64SigCacheAdd),
    (btcdRV64SigCacheAddDeferBase, btcdRV64SigCacheAddDefer), lockJump, unlockJump, nextJump,
    deleteJump, assignJump, barrierJump, (btcdRV64RWMutexLockBase, btcdRV64RWMutexLock),
    (btcdRV64RWMutexUnlockBase, btcdRV64RWMutexUnlock),
    (btcdRV64MapIterStartBase, btcdRV64MapIterStart), (btcdRV64MapDeleteBase, btcdRV64MapDelete),
    (btcdRV64MapAssignBase, btcdRV64MapAssign), (btcdRV64BarrierMoveBase, btcdRV64BarrierMove)]

/-- The trampoline leads to the function that waits for the lock. -/
theorem wait_stub : Stub waitJump btcdRV64SemacquireReadBase := by stub_run

/-- The trampoline leads to the slow path of the release after reading. -/
theorem wake_stub : Stub wakeJump btcdRV64ReadUnlockSlowBase := by stub_run

/-- The trampoline leads to the lookup. -/
theorem find_stub : Stub findJump btcdRV64MapAccess2Base := by stub_run

/-- The trampoline leads to the lock for writing. -/
theorem lock_stub : Stub lockJump btcdRV64RWMutexLockBase := by stub_run

/-- The trampoline leads to the release after writing. -/
theorem unlock_stub : Stub unlockJump btcdRV64RWMutexUnlockBase := by stub_run

/-- The trampoline leads to the start of an iteration. -/
theorem next_stub : Stub nextJump btcdRV64MapIterStartBase := by stub_run

/-- The trampoline leads to the deletion. -/
theorem delete_stub : Stub deleteJump btcdRV64MapDeleteBase := by stub_run

/-- The trampoline leads to the assignment. -/
theorem assign_stub : Stub assignJump btcdRV64MapAssignBase := by stub_run

/-- The trampoline leads to the write barrier. -/
theorem barrier_stub : Stub barrierJump btcdRV64BarrierMoveBase := by stub_run

end BtcLean.Impl.ISA.RV64.SigCache
