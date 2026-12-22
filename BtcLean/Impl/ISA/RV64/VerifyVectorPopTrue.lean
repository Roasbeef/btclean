import BtcLean.Impl.ISA.RV64.VerifyKeyHashPopTrue
import BtcLean.Impl.ISA.RV64.VerifyVectorDecisionStack
import BtcLean.Impl.ISA.RV64.VerifyVectorFailureFields

/-!
  # Deleting a true comparison result

  Checked claims:
  * The matching path deletes the single result byte and leaves the two original entries.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {u t : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {s : State}
open Core.SequencePool (headers payload)
open BtcLean.Impl.ISA.SpendImages
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- With the live guard and stack pointer, a matching comparison
deletes the single true byte before the next depth check. -/
theorem Decided.vectorReleaseWith {ctx : LoopFrame}
    (run : Decided hash signature key ptr address array s t)
    (pair : VectorAfterPair hash signature key ptr address array s ctx)
    (top : t.regs 2 = child sp)
    (cell : readLE t.mem (coreRV64EvalScriptBase + 0x6bba48) 8 = 0x6028)
    (guard : readLE t.mem 0x6028 8 = 0xc0ffee)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key = hash) :
    ∃ u, DeleteAt (payload 2) 1 (coreRV64EvalScriptBase + 6442) t u ∧
      u.pc = coreRV64EvalScriptBase + 6442 ∧ u.regs 8 = t.regs 8 ∧
      DepthRegs t.regs u.regs ∧ u.mem = popped (popSave t.mem t.regs) (headers 4) := by
  have stack := run.vectorHeader pair
  have item := (run.trueItem matchKey).1
  obtain ⟨_, pc, pass, _, _, _, image, _⟩ := run
  rw [decide_eq_true matchKey] at pc pass
  obtain ⟨link, arg⟩ := pass rfl
  exact popAllocatedWith (slot := headers 4 + 48) image size cell guard pc link (by decide) top
    arg stack.1 stack.2.1 (by decide) (poolSpan (by decide) |>.mono fun _ h => h.1)
    (by decide) (away (by decide)) (away (by decide)) item.1 (by decide) item.2.2

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
