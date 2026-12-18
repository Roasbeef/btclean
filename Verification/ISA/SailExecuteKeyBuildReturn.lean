import SailExecuteKeyBuildClear
import SailExecuteKeyBuildPublish

/-!
  # The paired return to the original CHECKSIG caller

  Keep the restricted constructor trace all the way through
  the actual RET. Both branches use the saved link from the
  caller that passed in the key and signature.

  Checked claims:
  * A parsed pair publishes the verifier. An error returns after
    clearing the output. Each return reaches CHECKSIG at +1728.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open PushFixture (ram below)
open EngineWitness.KeyHash (verifierSP ConstructorCode verifierResult verifierResult_framed
  verifierResult_link Emptied)
open Execute (verifierExit)

set_option maxRecDepth 65536

variable {b c : State}

/-- The constructor returns to CHECKSIG through its own measured image. -/
abbrev ConstructorReturn (b d : State) : Prop :=
  PairedReturn ram btcdRV64NewBaseSigVerifierBase btcdRV64NewBaseSigVerifier b (· = d)

/-- Both the tagged object and the error arm reach the actual
+1728 handler continuation after the same initial clear. -/
theorem leaveConstructor (blank : Emptied b c) (start : CheckedTrace newVerifierText b c)
    (code : ConstructorCode b.mem)
    (saved : readLE b.mem verifierSP 8 = btcdRV64OpcodeCheckSigBase + 1728)
    (nil : b.regs 22 = 0 → b.regs 23 = 0) :
    ∃ d, EngineWitness.KeyHash.Constructed b d ∧ ConstructorReturn b d := by
  have image := (code.result (verifierResult_framed b)).1
  have link := (verifierResult_link b).trans saved
  have read : DataAccess newVerifierText.readable verifierSP 8 := ⟨by decide, below (by decide)⟩
  by_cases ok : b.regs 22 = 0
  · obtain ⟨v, path, pc, mem, top, thread⟩ := publishRecord blank code ok
    rw [← mem] at image link
    have ret := verifierExit (p := newVerifierText) image (restricted code.2.1)
      read link top true
    simp only [↓reduceIte, ← pc, thread] at ret
    obtain ⟨before, d, trace, op, step, result⟩ := ret
    obtain ⟨ret, paired⟩ := returnPair (t := d) newVerifierFetches code.2.1 code.1
      ⟨before, d, (start.trans path).trans trace, op, step, rfl⟩
    refine ⟨d, ⟨ret, ?_⟩, paired⟩
    rw [mem] at result
    rw [ok, nil ok]
    exact result
  have mem : c.mem = verifierResult b := by rw [verifierResult, ite_eq_right ok, blank.mem]
  have pc := blank.pc
  rw [ite_eq_right ok] at pc
  rw [← mem] at image link
  have ret := verifierExit (p := newVerifierText) image (restricted code.2.1)
      read link blank.stack.1 false
  simp only [Bool.false_eq_true, ↓reduceIte, ← pc, blank.stack.2, blank.error.1,
    blank.error.2] at ret
  obtain ⟨before, d, trace, op, step, result⟩ := ret
  obtain ⟨ret, paired⟩ := returnPair (t := d) newVerifierFetches code.2.1 code.1
    ⟨before, d, start.trans trace, op, step, rfl⟩
  refine ⟨d, ⟨ret, ?_⟩, paired⟩
  rw [mem] at result
  exact result

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.leaveConstructor

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
