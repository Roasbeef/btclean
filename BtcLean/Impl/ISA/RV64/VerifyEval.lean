import BtcLean.Impl.ISA.RV64.VerifyFields

/-!
  # Calling the linked RV64 interpreter from VerifyScript

  Both empty scripts take the base-version interpreter path. Its
  code separator and error writes leave the enclosing work stacks
  unchanged. After each return the verifier continues at the link
  set by the corresponding JAL instruction.

  Checked claims:
  * The callee enters at the matching loader bias and returns true.
  * The verifier recovers its live arguments and empty work stacks.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {s t : State} {m : Memory}
  {bias sp guard canary fn link script data : Word} {response : State → Option State}

/-- The linked interpreter returned true and both work stacks remain empty. -/
def Back (base sp guard canary : Word) (r : Nat → Word)
    (m : Memory) (link : Word) (t : State) : Prop :=
  t.pc = base + link ∧ t.regs 10 = 1 ∧ t.regs 26 = sp + 56 ∧
  Live r sp guard t.regs ∧ Intact r sp canary m t.mem

private theorem child_aligned (aligned : sp.toNat % 8 = 0) : (child sp).toNat % 8 = 0 := by
  rw [child, BitVec.toNat_add]
  change (sp.toNat + 18446744073709549872) % 2 ^ 64 % 8 = 0
  omega

/-- Either empty program executes the checked interpreter body through
a successful return at the expected link without disturbing the stacks. -/
theorem evaluateKeeping (ctx : Context p s.mem bias sp (r 15) fn)
    (env : Environment p s.mem (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (args : EvalCall (bias + coreRV64VerifyScriptBase) sp guard r link script data s)
    (empty : EmptyScript p s.mem sp (r 15) script)
    (saved : Saved s.mem sp canary r)
    (obj : data = 216 ∨ data = 344) (even : link &&& ~~~1 = link) :
    CheckedArrives p s (fun t => t.regs 18 = s.regs 18 ∧
      t.pc = bias + coreRV64VerifyScriptBase + link ∧ t.regs 10 = 1 ∧ t.regs 26 = sp + 56 ∧
      Live r sp guard t.regs ∧ readLE t.mem (sp + 8) 8 = readLE s.mem (sp + 8) 8 ∧
      Written r sp canary s.mem t.mem) := by
  obtain ⟨target, ret, _, program, _, _, version, output, err, vector, live⟩ := args
  rw [eval_location] at target
  have fields : Fields sp (r 15) s.regs := by
    refine ⟨?_, err⟩
    rcases obj with rfl | rfl
    · exact .inl output
    · exact .inr output
  have stack : s.regs 2 = child sp + 1744 := by
    rw [live.1, child, BitVec.add_assoc, show (-1744 : Word) + 1744 = 0#64 by decide,
      BitVec.add_zero]
  have aligned : s.regs 1 &&& ~~~1 = s.regs 1 := by
    rw [ret, Guard.aligned_add ctx.exec.1 even]
  have baseVersion : (s.regs 14).truncate 32 = 0 := by
    rw [version]
    rfl
  have repr : Eval.Empty p s.mem (child sp) (s.regs 11) := program.symm ▸ empty.1
  have call := Eval.returns_empty env.warm ctx.readChild ctx.writeChild (child_aligned ctx.words)
    stack aligned baseVersion (env.guardAccess fields) repr
    (env.outputs ctx.write ctx.words fields).1
  have entry : (⟨bias + coreRV64EvalScriptBase, s.regs, s.mem⟩ : State) = s := by rw [← target]
  rw [entry] at call
  obtain ⟨before, t, trace, _, last, pc, restored, yes, frame⟩ := call
  obtain ⟨_, top, gp, tp, s0, s1, s2, s3, s4, _, _, s7, s8, _, s10, _⟩ := restored
  refine ⟨t, trace.tail last, s2, pc.trans ret, yes, s10.trans vector, ?_,
    env.written fields frame saved⟩
  simpa only [Live, top, gp, tp, s0, s1, s3, s4, s7, s8] using live

/-- Either empty program executes the checked interpreter body through
a successful return at the expected link without disturbing the stacks. -/
theorem evaluate (ctx : Context p s.mem bias sp (r 15) fn)
    (env : Environment p s.mem (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (args : EvalCall (bias + coreRV64VerifyScriptBase) sp guard r link script data s)
    (empty : EmptyScript p s.mem sp (r 15) script)
    (headers : Stacks sp s.mem) (saved : Saved s.mem sp canary r)
    (obj : data = 216 ∨ data = 344) (even : link &&& ~~~1 = link) :
    CheckedArrives p s (fun t => t.regs 18 = s.regs 18 ∧
      Back (bias + coreRV64VerifyScriptBase) sp guard canary r s.mem link t) := by
  obtain ⟨t, run, witness, ret, yes, vec, live, _, keep, words, intact⟩ :=
    evaluateKeeping ctx env args empty saved obj even
  exact ⟨t, run, witness, ret, yes, vec, live, keep, headers.after words, intact⟩

/-- After its two zero fills the verifier evaluates the empty input
script. It resumes at the link with success and empty stacks. -/
theorem runSig (ctx : Context p s.mem bias sp (r 15) fn)
    (env : Environment p s.mem (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (runtime : Memset.Runtime p fn response)
    (fill : Fill (bias + coreRV64VerifyScriptBase) sp guard r 168 217 s)
    (saved : Saved s.mem sp canary r)
    (empty : EmptyScript p s.mem sp (r 15) (r 10)) :
    ∃ t, Memset.Via p fn response [sp + 217, sp + 258] s t ∧
      t.regs 18 = s.regs 18 ∧
      Back (bias + coreRV64VerifyScriptBase) sp guard canary r s.mem 224 t := by
  obtain ⟨entry, calls, args, wit, _, written, headers, kept⟩ :=
    prepareSig ctx runtime fill saved
  obtain ⟨t, run, witness, pc, yes, vec, live, changes, intact⟩ :=
    evaluate (ctx.after written) (env.after written) args (empty.after written)
      headers kept (by decide) (by decide)
  have path : Memset.Via p fn response [] entry t := run
  exact ⟨t, calls.append path, witness.trans wit, pc, yes, vec, live,
    written.trans changes, intact⟩

/-- After its two zero fills the verifier evaluates the empty spent output
script. It resumes at the link with success and empty stacks. -/
theorem runPk (ctx : Context p s.mem bias sp (r 15) fn)
    (env : Environment p s.mem (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (runtime : Memset.Runtime p fn response)
    (fill : Fill (bias + coreRV64VerifyScriptBase) sp guard r 276 345 s)
    (pointer : s.regs 26 = sp + 56) (saved : Saved s.mem sp canary r)
    (empty : EmptyScript p s.mem sp (r 15) (r 11)) :
    ∃ t, Memset.Via p fn response [sp + 345, sp + 386] s t ∧
      Back (bias + coreRV64VerifyScriptBase) sp guard canary r s.mem 328 t := by
  obtain ⟨entry, calls, args, _, _, written, headers, kept⟩ :=
    preparePk ctx runtime fill pointer saved
  obtain ⟨t, run, _, pc, yes, vec, live, changes, intact⟩ :=
    evaluate (ctx.after written) (env.after written) args (empty.after written)
      headers kept (by decide) (by decide)
  have path : Memset.Via p fn response [] entry t := run
  exact ⟨t, calls.append path, pc, yes, vec, live, written.trans changes, intact⟩

end BtcLean.Impl.ISA.RV64.Verify
