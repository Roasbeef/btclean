import SailVerifyKeyHashPath

/-!
  # The RV64 signature marker and counted payload

  Checked claims:
  * Each header width uses the reached insert and zero shifts.
    The payload and actual builder return follow the measured call.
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

variable {s t : State} {link top src dst k : Word}
  {r : Nat → Word} {n count : Nat}

/-- The checked path ends in the original zero-count service.
The memory equality is part of the measured response. -/
theorem shift (run : ZeroMove link top src dst s t) : SigPath s t := by
  obtain ⟨call, path, pc, _, _, _, _, _, _, count, _, _, reply, _, same⟩ := run
  exact (SigPath.checked path).tail (.inr ⟨reply, .inl ⟨.inl ⟨pc, count⟩, same⟩⟩)

/-- Inserting a single byte also executes the checked size update
and the return to the marker's caller. -/
theorem inserted (run : Inserted k s t) : SigPath s t := by
  obtain ⟨back, slide, rest⟩ := run.path
  exact (shift slide).trans (SigPath.returned rest)

/-- The marker either suffices, precedes a second insertion, or
leaves two length bytes to be written after a zero shift. -/
theorem header (run : HeaderSteps n s t) : SigPath s t := by
  unfold HeaderSteps byWidth at run
  split at run
  · subst t
    exact .refl
  split at run
  · obtain ⟨_, steps, extra⟩ := run
    exact (SigPath.checked steps).trans (inserted extra)
  obtain ⟨_, slide, steps⟩ := run
  exact (shift slide).trans (SigPath.checked steps)

/-- Both storage variants resume from their own measured shift
and return through the same checked payload loop. -/
theorem payload {back : State} (ready : PayloadReady r src dst n s back)
    (written : PayloadWritten r src dst count n back t) : SigPath s t :=
  (shift ready.call).trans (SigPath.returned written.path)

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.shift
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.inserted
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.header
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.payload

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
