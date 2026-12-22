import BtcLean.Impl.ISA.RV64.VerifyKeyHashThird
import BtcLean.Impl.ISA.RV64.VerifyVectorEarlier

/-!
  # The final vector end pointer

  Checked claims:
  * The checked release updates the length to three without changing the storage capacity.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifyWitness (sp away)

set_option maxRecDepth 65536

variable {signature key : List UInt8} {ptr address array fresh : Word} {u t : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {out : State}
open BtcLean.Impl.ISA.SpendImages

/-- Publishing the third vector restores the stack's three-item
depth, with the same begin pointer and four-item capacity. -/
theorem Copied.vectorHeader (run : Copied ptr address array fresh signature key out u)
    (back : Released u t) (done : VectorHashed signature key ptr address array fresh out) :
    Core.Output.Header t.mem (sp + 56) array (array + 72) (array + 96) := by
  obtain ⟨rfl, _, _⟩ := run.kept
  obtain ⟨_, _, _, _, _, _, _, dst, stack⟩ := done
  have h := stack.header
  rw [dst] at h
  refine ⟨?_, ?_, ?_⟩
  · exact (run.priorRead back (keepLow (VerifySequenceFixture.kept (by decide)))
      (away (by decide)) (away (by decide))).trans h.1
  · rw [back.effect.2.2, published]
    exact readLE_store64 ..
  exact (run.priorRead back (keepLow (VerifySequenceFixture.kept (by decide)))
    (away (by decide)) (away (by decide))).trans h.2.2

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
