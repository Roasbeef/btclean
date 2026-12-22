import RattleVerifyRetire
import BtcLean.Impl.ISA.X86.VerifySavedPairReleaseFrame

/-!
  # The incoming frame at the Core return block

  Keep the actual response to the final delete. It supplies
  the saved guard, link and answer needed by the guarded block.

  Checked claims:
  * The ready frame supplies a common checked and Rattle return.
-/

namespace BtcLean.Impl.ISA.X86.Rattle

open Verify Verify.SequencePool Verify.SequencePool.KeyHash
open Verify.SequencePool.KeyHash.Backup
open BtcLean.Impl.ISA.SpendImages (coreAMD64VerifyScriptBase)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {ok : Bool} {s : State}

/-- The response to the final array delete reaches offset 836 with
the saved answer, caller frame, code and thread guard intact. -/
structure RetireReady (flags : Script.Flags) (ok : Bool) (s : State) : Prop where
  /-- The response resumes after the sized delete call. -/
  pc : s.pc = coreAMD64VerifyScriptBase + 836
  /-- The thread base is unchanged. -/
  tls : s.fsBase = 0x6000
  /-- The caller makes no demands on the returned arithmetic flags. -/
  unknown : s.flags = .unknown
  /-- RSP has returned to the main verifier frame. -/
  top : s.regs 4 = sp + 1872
  /-- RBP addresses the saved registers and canary. -/
  bp : s.regs 5 = sp + 2624
  /-- R12 holds the selected public Boolean. -/
  verdict : s.regs 12 = Verify.answer ok
  /-- The original guarded caller and the mapped verifier are live. -/
  env : Cleanup permissions live coreAMD64VerifyScriptBase sp 0x6000
    0xc0ffee 0x5000 (flagRegisters flags) s.mem

/-- The checked return and the twelve actual cycles share a single
input, output and byte memory, including the status field. -/
def RetireRun (flags : Script.Flags) (ok : Bool) (s t : State) : Prop :=
  RetireReady flags ok s ∧ Returns permissions s (· = t) ∧ Runs true s t 12 ∧
    t.mem = s.mem ∧ t.pc = 0x5000 ∧ t.fsBase = 0x6000 ∧
    GetOp.Restored (flagRegisters flags) t.regs ∧ t.regs 0 = Verify.answer ok

/-- The actual continuation executes the canary comparison and
restores the selected public verdict in both processor models. -/
theorem RetireReady.run (h : RetireReady flags ok s) :
    ∃ t, RetireRun flags ok s t := by
  have env := h.env
  have val := h.verdict
  have bp := h.bp
  have pc := h.pc
  have tls := h.tls
  obtain ⟨addr, rs, f, heap, fs⟩ := s
  dsimp only at pc tls
  subst pc tls
  obtain ⟨_, _, t, path, run, rfl, link, thread, regs, answer, memory⟩ :=
    verify_retire (f := f) env.code.1 env.access (by decide) env.key.1 (by decide)
      env.key.2.2.2 env.stack env.link env.saved bp env.code.2.1
  refine ⟨t, h, path, run, memory, link, thread, regs, ?_⟩
  rw [answer, val]
  cases ok <;> rfl

#assert_axioms RetireReady
#assert_axioms RetireRun
#assert_axioms RetireReady.run

end BtcLean.Impl.ISA.X86.Rattle
