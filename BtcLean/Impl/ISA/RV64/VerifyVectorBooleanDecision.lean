import BtcLean.Impl.ISA.RV64.VerifyKeyHashBooleanDecision
import BtcLean.Impl.ISA.RV64.VerifyVectorBooleanFields

/-!
  # The linked Boolean branch with a possibly null prefix

  Checked claims:
  * The checked branch uses the exact equality of the two twenty-byte operands.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

open VerifySequenceFixture (kept)
variable {hash signature key : List UInt8} {ptr address array : Word} {v w t : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {s : State}
open BtcLean.Impl.ISA.SpendImages
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Core tests the same saved bit after publishing the Boolean.
This leads either to the error block or to the linked popstack. -/
theorem Filled.vectorBranch {ctx : LoopFrame}
    (run : Filled hash signature key ptr address array s v)
    (pair : VectorAfterPair hash signature key ptr address array s ctx) (size : hash.length = 20) :
    ∃ t, Decided hash signature key ptr address array s t := by
  obtain ⟨last, code⟩ := run.vectorFields pair
  have ⟨_, pc, dst, len, slot, bit, inv, kept, image, mem⟩ := run
  obtain ⟨_, _, _, _, _, state⟩ := pair
  obtain ⟨_, obj, _, regs⟩ := state.regs
  have top := (kept 2 (by decide)).trans regs.1.1
  have head := (kept 9 (by decide)).trans (regs.1.2.2.2.1.trans obj)
  obtain ⟨mapped, ex⟩ := image.interpreter size
  obtain ⟨w, start, site, check, saved, after⟩ :=
    commitResult mapped ex top head dst len slot last code
  rw [← pc] at start
  have current := image.trace start
  obtain ⟨t, finish, target, link, flag, keep, heap⟩ :=
    branchResult (current.interpreter size).1 ex ((saved.1 9 (by decide)).trans head)
      (check.trans bit)
  rw [← site] at finish
  have held := saved.trans keep
  refine ⟨t, ⟨v, run, start.trans finish⟩, target, link,
    flag.trans (check.trans bit), held.2.trans inv,
    fun j hj => (held.1 j hj).trans (kept j hj), current.trace finish, ?_⟩
  rw [heap, after, mem]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
