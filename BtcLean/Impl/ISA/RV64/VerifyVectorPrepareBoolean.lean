import BtcLean.Impl.ISA.RV64.VerifyKeyHashPrepareBoolean
import BtcLean.Impl.ISA.RV64.VerifyVectorBooleanChoice
import BtcLean.Impl.ISA.RV64.VerifyVectorBooleanReady

/-!
  # Preparing the comparison result

  Checked claims:
  * Both equality cases select the correct result vector above a possible null signature.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word} {u t : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {s out : State}
open BtcLean.Impl.ISA.SpendImages
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The run chooses the initialized source and, only for a match,
obtains a fresh one-byte result buffer. It reaches the linked header
stores with the comparison still in s0. -/
theorem VectorAfterPair.prepareFrom {ctx : LoopFrame}
    (pair : VectorAfterPair hash signature key ptr address array s ctx)
    (origin : VectorHandlerHistory sig hash signature key ptr address array fresh out)
    (size : hash.length = 20) (sa : signature.length ≤ 520) (kb : key.length ≤ 520) :
    ∃ u, PreparedBoolean hash signature key ptr address array s u := by
  have arr := (origin.reuse sa kb).1
  have state := pair.2.2.2.2.2
  obtain ⟨_, _, _, regs⟩ := state.regs
  obtain ⟨t, choice⟩ := pair.choose size arr
  obtain ⟨u, ready⟩ := choice.provide state.image size regs.1.1 (origin.booleanSpace sa kb)
  have ⟨path, _, _, _, _, _, saved, heap, value⟩ := choice
  have ⟨_, _, _, _, _, keep, mem⟩ := ready
  refine ⟨u, arr, ⟨t, choice, ready⟩, ?_, saved.trans keep,
    mem.trans heap, ?_⟩
  · rw [mem]
    exact state.image.trace path
  rw [mem, value]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
