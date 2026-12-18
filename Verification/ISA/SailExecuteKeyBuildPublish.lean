import SailExecuteKeyBuildRecord
import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierConstructed

/-!
  # Publishing the parsed verifier

  Follow the success test with its tag store and local copy,
  under the restricted constructor text and memory permissions.

  Checked claims:
  * A nil error publishes the actual saved object to the
    constructor output.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open PushFixture (below)
open EngineWitness (writable)
open EngineWitness.KeyHash (verifierSP ConstructorCode verifierEmpty_framed verifierTagged
  verifierTagged_framed verifierResult Emptied)
open Execute (verifierTag verifierPublish)

set_option maxRecDepth 65536

variable {b c : State}

/-- The successful branch tags the object and copies the stored
verifier fields under the same measured constructor image. -/
theorem publishRecord (blank : Emptied b c) (code : ConstructorCode b.mem)
    (ok : b.regs 22 = 0) :
    CheckedArrives newVerifierText c (fun d =>
      d.pc = btcdRV64NewBaseSigVerifierBase + 548 ∧ d.mem = verifierResult b ∧
      d.regs 2 = verifierSP ∧ d.regs 27 = b.regs 27) := by
  have image := (code.result (verifierEmpty_framed b)).1
  rw [← blank.mem] at image
  have write : Span newVerifierText.writable verifierSP 584 := writable (by decide) (by decide)
  obtain ⟨v, start, atCopy, mem, stack, g, src, dst⟩ :=
    verifierTag (p := newVerifierText) image (restricted code.2.1) code.safe
      write (by decide) blank.stack.1 (blank.src ok)
  have enter := blank.pc
  rw [ite_eq_left ok] at enter
  rw [← enter] at start
  rw [blank.mem] at mem
  have mapped := (code.result (verifierTagged_framed b)).1
  change v.mem = verifierTagged b at mem
  rw [← mem] at mapped
  obtain ⟨d, trace, here, copied, sp, tls, _⟩ :=
    verifierPublish (p := newVerifierText) mapped (restricted code.2.1)
      code.safe write (by decide) stack (below (by decide)) src dst
  rw [← atCopy] at trace
  rw [mem] at copied
  refine ⟨d, start.trans trace, here, ?_, sp, tls.trans (g.trans blank.stack.2)⟩
  rw [verifierResult, ite_eq_left ok, copied]

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.publishRecord

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
