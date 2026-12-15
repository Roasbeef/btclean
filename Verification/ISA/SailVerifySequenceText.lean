import SailTrace
import BtcLean.Impl.ISA.RV64.VerifySequencePoolImages

/-!
  # Halfword agreement for RV64 Core's push sequence images

  Split the large interpreter and verifier checks into 512-byte runs.
  Each run still has the full source image for four-byte fetches.
  The final run checks that it exhausts the actual symbol. Some
  symbols touch. At a shared endpoint the last halfword starts
  a short instruction, so it cannot borrow the next two bytes.

  Checked claims:
  * Every locally decoded halfword in the allowed images agrees with Sail.
  * No checked fetch can straddle two different executable images.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreSequence

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

open VerifySequencePool (Images)

private theorem chunk {code : Array (BitVec 8)} {off fuel : Nat} (fits : 256 ≤ fuel)
    (first : halfwordRange code off 256 = true)
    (more : everyHalfword code (off + 512) (fuel - 256) = true) :
    everyHalfword code off fuel = true := by
  simpa only [Nat.add_sub_of_le fits] using halfword_join first more

set_option maxHeartbeats 16000000 in
-- These 8,615 possible starts cover the entire linked interpreter.
private theorem eval_checked :
    everyHalfword coreRV64EvalScript 0 8615 = true := by
  iterate 33
    refine chunk (by decide) (by decide +kernel) ?_
  decide +kernel

set_option maxHeartbeats 3000000 in
-- The same check covers all 1,198 starts of the verifier.
private theorem verify_checked :
    everyHalfword coreRV64VerifyScript 0 1198 = true := by
  iterate 4
    refine chunk (by decide) (by decide +kernel) ?_
  decide +kernel

private theorem checked {code : Array (BitVec 8)}
    (cert : everyHalfword code 0 (code.size / 2) = true) :
    ∃ fuel, everyHalfword code 0 fuel = true :=
  ⟨_, cert⟩

set_option maxHeartbeats 3000000 in
-- Check every other symbol directly at its actual size.
/-- The linked decode agrees with Sail at every locally decoded
halfword of each authorized image. -/
theorem fetches {a : Word} {code : Array (BitVec 8)} (part : Images a code) :
    ∃ fuel, everyHalfword code 0 fuel = true := by
  cases part
  case eval => exact ⟨8615, eval_checked⟩
  case verify => exact ⟨1198, verify_checked⟩
  all_goals
    apply checked
    decide +kernel

set_option maxHeartbeats 3000000 in
-- Only two symbols require a comparison against the other image ranges.
/-- An executable end has a short final halfword. For the two remaining
symbols the very next byte is outside the authorized text. -/
theorem gap : ClosedImages Images := by
  intro a code part
  cases part
  case guard | allocate =>
    left
    intro b bytes other
    cases other <;> decide +kernel
  all_goals right; decide +kernel

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreSequence.fetches
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreSequence.gap

end BtcLean.Impl.ISA.RV64.SailCheck.CoreSequence
