import SailExecuteKeyBuildRecord
import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierConstructed

/-!
  # The constructor's local record and output clear

  Restrict every instruction to the constructor image. The
  local copy preserves the original error pair before either
  branch clears the full output region.

  Checked claims:
  * The linked constructor copies the measured record.
  * Its two branches clear the same 288-byte destination.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness.Split (regs)
open PushFixture (below)
open BtcLean.Impl.ISA.Scan (Framed)
open EngineWitness (writable)
open EngineWitness.KeyHash (verifierSP ConstructorCode verifierLocal verifierLocal_framed Emptied)
open Execute (verifierSpill verifierTransfer saveVerifier_framed verifierTest zeroVerifierRegion)

set_option maxRecDepth 65536

variable {b : State}

/-- The constructor saves both copies of the verifier fields and the
original error pair inside its restricted frame. -/
theorem saveRecord (code : ConstructorCode b.mem)
    (pc : b.pc = btcdRV64NewBaseSigVerifierBase + 132) (top : b.regs 2 = verifierSP) :
    CheckedArrives newVerifierText b (fun c =>
      c.pc = btcdRV64NewBaseSigVerifierBase + 282 ∧ c.mem = verifierLocal b ∧
      c.regs 2 = verifierSP ∧ c.regs 27 = b.regs 27 ∧ c.regs 6 = verifierSP + 64 ∧
      c.regs 22 = b.regs 22 ∧ c.regs 23 = b.regs 23) := by
  have write : Span newVerifierText.writable verifierSP 584 := writable (by decide) (by decide)
  obtain ⟨z, path, here, mem, stack, g, dst, src, tag, obj⟩ :=
    verifierSpill (p := newVerifierText) code.1 (restricted code.2.1)
      code.safe write (by decide) top
  rw [← pc] at path
  have frame : Framed b.mem z.mem (verifierSP + 176) 112 := by
    rw [mem]
    exact saveVerifier_framed _ _ _
  obtain ⟨c, trace, next, heap, sp, tls, ptr, a, d⟩ :=
    verifierTransfer (p := newVerifierText)
      (frame.mapped (code.safe.storeField 176 112 (by decide)) code.1)
      (restricted code.2.1) code.safe write (by decide) stack (below (by decide)) src dst
  rw [← here] at trace
  rw [mem] at heap
  exact ⟨c, path.trans trace, next, heap, sp, tls.trans g, ptr, a.trans tag, d.trans obj⟩

/-- Either selected branch clears the full output before returning
or publishing the verifier object. -/
theorem clearOutput (code : ConstructorCode b.mem)
    (pc : b.pc = btcdRV64NewBaseSigVerifierBase + 132) (top : b.regs 2 = verifierSP) :
    ∃ c, CheckedTrace newVerifierText b c ∧ Emptied b c := by
  obtain ⟨v, path, here, mem, stack, g, src, tag, obj⟩ := saveRecord code pc top
  have frame : Framed b.mem v.mem (verifierSP + 64) 224 := by
    rw [mem]
    exact verifierLocal_framed _
  have mapped := frame.mapped (code.safe.storeField 64 224 (by decide)) code.1
  let ok := decide (b.regs 22 = 0)
  have test : v.regs 22 = 0 ↔ ok = true := by rw [tag, decide_eq_true_eq]
  obtain ⟨z, trace, atClear, same, sp, tls, ptr, stop, keep, a, d⟩ :=
    verifierTest (p := newVerifierText) mapped (restricted code.2.1) stack src ok test
  rw [← here] at trace
  rw [← same] at mapped
  obtain ⟨c, stores, done, writes, regs⟩ :=
    zeroVerifierRegion (p := newVerifierText) mapped (restricted code.2.1)
      (code.safe.storeField 296 288 (by decide))
      (writable (by decide) (by decide)) (by decide) ok atClear ptr stop
  obtain ⟨stack', thread, addr, _, itab, data⟩ := regs
  rw [same, mem] at writes
  have checked : CheckedTrace newVerifierText b c := (path.trans trace).trans stores
  refine ⟨c, checked, checked.mono (textAllowed _ _), ?_, writes,
    ⟨stack'.trans sp, thread.trans (tls.trans g)⟩, ⟨itab.trans (a.trans tag),
      data.trans (d.trans obj)⟩, fun nil => addr.trans (keep (decide_eq_true nil))⟩
  simpa only [ok, decide_eq_true_eq] using done

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.saveRecord
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.clearOutput

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
