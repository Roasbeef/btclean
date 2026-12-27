import BtcLean.Impl.ISA.RV64.Stub
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.StackImages
import BtcLean.Impl.ISA.TokenizerImages

/-!
  # The trampolines of the package chainhash on RV64

  TaggedHash and HashB reach the allocator and sha256.Sum256 through the same
  two trampolines.
-/

namespace BtcLean.Impl.ISA.RV64.Stub

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 32768

/-- The trampoline to the allocator. -/
abbrev newJump : Word × Array (BitVec 8) :=
  (btcdRV64NewObjectTrampolineBase, btcdRV64NewObjectTrampoline)

/-- The trampoline to Sum256. -/
abbrev singleJump : Word × Array (BitVec 8) :=
  (btcdRV64Sha256TrampolineBase, btcdRV64Sha256Trampoline)

/-- The first trampoline continues at the allocator. -/
theorem new_stub : Stub newJump btcdRV64NewObjectBase := by stub_run

/-- The second trampoline continues at Sum256. -/
theorem single_stub : Stub singleJump btcdRV64Sha256Base := by stub_run

end BtcLean.Impl.ISA.RV64.Stub
