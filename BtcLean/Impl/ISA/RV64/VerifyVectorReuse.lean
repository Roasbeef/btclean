import BtcLean.Impl.ISA.RV64.VerifyKeyHashReuse
import BtcLean.Impl.ISA.RV64.VerifyVectorLive

/-!
  # The reusable allocation after discarding the duplicate

  Checked claims:
  * The third allocation supplies twenty fresh bytes even for shorter keys.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)

set_option maxRecDepth 65536

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
open BtcLean.Impl.ISA.TokenizerImages
variable {out : State}
open Core.SequencePool (headers payload)
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Twenty bytes in the third payload slot are separate from all
surviving items even if the copied key occupied fewer bytes. -/
theorem VectorHandlerHistory.reuse
    (origin : VectorHandlerHistory sig hash signature key ptr address array fresh out)
    (sa : signature.length ≤ 520) (kb : key.length ≤ 520) :
    array = headers 4 ∧ fresh = payload 2 ∧
    Core.Heap.Fresh (retained ptr address array signature key)
      permissions.readable permissions.writable 0 0 (payload 2) 20 := by
  obtain ⟨_, _, _, _, earlier, _, _, _, _, _, _, _, _, step, _⟩ := origin
  have early := earlier sa kb
  obtain ⟨arr, addr⟩ := VerifySequencePool.hashLayout rfl step
  refine ⟨arr, addr, ?_⟩
  rw [arr]
  have space := (early.reserve (by decide : 20 ≤ 520)).array (by decide : 4 ≤ 2000)
  exact space.payloadFresh VerifySequencePool.access (by simp) (by simp)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
