import BtcLean.Impl.ISA.SigCacheCallImages
import BtcLean.Impl.ISA.SigCacheImages
import BtcLean.Impl.ISA.StackImages

/-!
  # The linked code behind btcd's signature cache on x86-64

  Exists and Add call the runtime directly. This module lists the code that
  each method runs or calls.
-/

namespace BtcLean.Impl.ISA.X86.SigCache

open BtcLean.Impl.ISA.SpendImages

/-- The code that Exists runs or calls. -/
def existsCodes : List (BitVec 64 × Array (BitVec 8)) :=
  [(btcdAMD64SigCacheExistsBase, btcdAMD64SigCacheExists),
    (btcdAMD64SemacquireReadBase, btcdAMD64SemacquireRead),
    (btcdAMD64ReadUnlockSlowBase, btcdAMD64ReadUnlockSlow),
    (btcdAMD64MapAccess2Base, btcdAMD64MapAccess2),
    (btcdAMD64MemEqualBase, btcdAMD64MemEqual),
    (btcdAMD64MemEqualBodyBase, btcdAMD64MemEqualBody)]

/-- The code that Add runs or calls. -/
def addCodes : List (BitVec 64 × Array (BitVec 8)) :=
  [(btcdAMD64SigCacheAddBase, btcdAMD64SigCacheAdd),
    (btcdAMD64SigCacheAddDeferBase, btcdAMD64SigCacheAddDefer),
    (btcdAMD64RWMutexLockBase, btcdAMD64RWMutexLock),
    (btcdAMD64RWMutexUnlockBase, btcdAMD64RWMutexUnlock),
    (btcdAMD64MapIterStartBase, btcdAMD64MapIterStart),
    (btcdAMD64MapDeleteBase, btcdAMD64MapDelete),
    (btcdAMD64MapAssignBase, btcdAMD64MapAssign),
    (btcdAMD64BarrierMoveBase, btcdAMD64BarrierMove)]

end BtcLean.Impl.ISA.X86.SigCache
