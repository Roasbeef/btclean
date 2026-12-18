import SailVerifyKeyHashBuilder
import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerEntry

/-!
  # Pairing the RV64 FindAndDelete loop and temporary release

  Checked claims:
  * Every scan leg preserves its measured zero shift or checked trace.
    Only the allocated pattern takes the release path.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

set_option maxRecDepth 65536

variable {s t : State} {hash signature : List UInt8} {array data : Word} {n : Nat}

/-- Every visited leg contributes either a checked client segment
or an actual zero shift from one of the two scan sites. -/
theorem deleteSteps (run : DeleteSteps s t) : SigPath s t := by
  induction run with
  | refl => exact .refl
  | tail _ leg ih =>
    rcases leg with path | ⟨_, _, _, _, slide⟩
    · exact ih.trans (SigPath.checked path)
    exact ih.trans (shift slide)

/-- Include the checked return after scanning the actual script. -/
theorem deleted [Core.CallerMemory (BitVec 64)]
    (run : Deleted hash signature s t) : SigPath s t := by
  obtain ⟨_, steps, ret⟩ := run.path
  exact (deleteSteps steps).trans (SigPath.returned ret)

/-- The resolved free at the release link returns with guest
memory unchanged before the helper reloads its arguments. -/
theorem releasedPattern (run : ReleasedPattern s t) : SigPath s t := by
  obtain ⟨_, _, path, pc, link, _, _, arg, _, reply, _, memory, rest⟩ := run
  exact ((SigPath.checked path).tail
    (.inr ⟨reply, .inl ⟨.inr (.inr ⟨pc, link, arg⟩), memory⟩⟩)).trans (SigPath.checked rest)

/-- Only the pattern backed by the allocated buffer needs the
resolved free before the next encoding test. -/
theorem cleaned (run : Cleaned array data n s t) : SigPath s t := by
  have trace := run.path
  split at trace
  · exact SigPath.checked trace.2
  obtain ⟨_, _, path, release⟩ := trace
  exact (SigPath.checked path).trans (releasedPattern release)

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.deleteSteps
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.deleted
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.releasedPattern
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.cleaned

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
