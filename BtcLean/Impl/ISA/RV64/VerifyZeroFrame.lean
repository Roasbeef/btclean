import BtcLean.Impl.ISA.RV64.VerifyZeroEntry

/-!
  # The outer RV64 verifier frame across OP_0

  The interpreter fills the main stack header in the verifier frame.
  Its one allocation leaves the adjacent copy header and the saved
  registers alone. The verifier can still read its guard and delete
  entry before returning to its caller.

  Checked claims:
  * Protected reads of the original caller's memory survive EvalScript.
  * The verifier retains its empty stack copy, saved registers and guard.
  * The stack element has no payload to release.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open Eval.Copy (Success ViaCopy)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {s t : State} {r : Nat → Word}
  {bias base sp fn guard canary fresh a : Word} {live remaining : Word → Prop}
  {response : State → Option State} {k : Nat}

/-- All live reads outside the verifier, interpreter, helper and
optional status retain the values at the second interpreter entry. -/
theorem readAfterItem (call : EvalCall base sp guard r 328 (r 11) 344 s)
    (effects : Eval.Copy.OutsideReads live s.regs (child sp) s.mem t.mem)
    (span : Span live a k) (below : DisjointRead (child sp + -112) 112 a k)
    (away : Outside sp (r 15) a k) : readLE t.mem a k = readLE s.mem a k := by
  obtain ⟨_, _, dst, _, _, _, _, data, status, _⟩ := call
  have fields : Fields sp (r 15) s.regs := ⟨.inr data, status⟩
  apply Eq.trans _ (Eval.result_read _ (fields.outside away))
  apply effects _ _ span below away.2.1
  · rw [dst]
    exact away.1.storeField 56 24 (by decide)
  rw [status]
  exact away.2.2

/-- All live reads outside the verifier, interpreter, helper and
optional status retain the values at the second interpreter entry. -/
theorem zeroRead (call : EvalCall base sp guard r 328 (r 11) 344 s)
    (done : Success p live s.regs s.mem (child sp) fresh t)
    (span : Span live a k) (below : DisjointRead (child sp + -112) 112 a k)
    (away : Outside sp (r 15) a k) : readLE t.mem a k = readLE s.mem a k :=
  readAfterItem call done.2.2.2.2.2.2.outside span below away

/-- The allocated element is readable, has a null payload pointer
and has zero byte capacity. -/
theorem zeroItem (call : EvalCall base sp guard r 328 (r 11) 344 s)
    (done : Success p live s.regs s.mem (child sp) fresh t) :
    OneItem p t.mem sp fresh 0 0 := by
  obtain ⟨_, _, dst, _⟩ := call
  obtain ⟨_, _, _, alloc, header, ⟨⟨data, _, limit⟩, _⟩, _⟩ := done
  rw [dst] at header
  have aligned := alloc.2.2.1
  exact ⟨singleHeader header, alloc.1.1, alloc.1.2.1, by omega, data, limit⟩

/-- The verifier's empty stack copy and saved registers survive
a push and any later evaluation preserving these caller fields. -/
theorem frameAfterItem (env : Environment p s.mem base sp (r 15) guard canary)
    {site : Word} (call : EvalCall site sp guard r 328 (r 11) 344 s)
    (span : Span live sp 720)
    (effects : Eval.Copy.OutsideReads live s.regs (child sp) s.mem t.mem)
    (copy : EmptyCopy s.mem sp) (saved : Saved s.mem sp canary r) :
    EmptyCopy t.mem sp ∧ Saved t.mem sp canary r := by
  obtain ⟨_, _, dst, _, _, _, _, data, status, _⟩ := call
  have fields : Fields sp (r 15) s.regs := ⟨.inr data, status⟩
  have below : DisjointRead (child sp + -112) 112 sp 720 := by
    have top : child sp = child sp + -144 + 144 := by
      rw [BitVec.add_assoc, show (-144 : Word) + 144 = 0#64 by decide, BitVec.add_zero]
    rw [Eval.Numeric.readerBase top]
    exact (scratchApart top).storeField 32 112 (by decide)
  have keep (off : Word) (hi : off.toNat + 8 ≤ 720)
      (area : (80 ≤ off.toNat ∧ off.toNat + 8 ≤ 104) ∨ 600 ≤ off.toNat) :
      readLE t.mem (sp + off) 8 = readLE s.mem (sp + off) 8 := by
    apply Eq.trans _ (env.resultWord fields off hi (by omega))
    apply effects
    · simpa using span.field off.toNat 8 hi
    · simpa using below.field off.toNat 8 hi
    · simpa using (child_apart sp).field off.toNat 8 hi
    · rw [dst]
      apply DisjointRead.atOffsets
      intro i
      rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      have bound := i.isLt
      change 24 ≤ (2 ^ 64 - 56 + (off.toNat + i.val % 2 ^ 64) % 2 ^ 64) % 2 ^ 64
      omega
    · rw [status]
      intro nz
      simpa using (env.status nz).2.1.field off.toNat 8 hi
  refine ⟨?_, saved.after (fun off lo hi => keep off hi (.inr lo))⟩
  simpa (disch := decide) only [EmptyCopy, keep] using copy

/-- The copy helper allocation and protected reads supply the code,
frame and guard required to release the allocated stack. -/
theorem Zero.cleanupWith (h : Zero p live remaining m bias sp guard canary r)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (stack : r 2 = sp + 720) (link : r 1 &&& ~~~1 = r 1)
    (call : EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 s)
    (intact : Intact r sp canary m s.mem)
    (via : ViaCopy p live response (bias + coreRV64EvalScriptBase) (child sp) fresh s t)
    (alloc : StackMove.Allocation live p fresh)
    (effects : Eval.Copy.OutsideReads live s.regs (child sp) s.mem t.mem)
    (guardWord : readLE t.mem guard 8 = readLE s.mem guard 8) :
    Text.Mapped (bias + coreRV64VerifyScriptBase) truthCode t.mem ∧
    TextAccess p (bias + coreRV64VerifyScriptBase) truthCode.size ∧
    EmptyCopy t.mem sp ∧ StatusSlot p remaining sp guard fresh (r 15) ∧
    Cleanup p remaining (bias + coreRV64VerifyScriptBase) sp guard canary r t.mem := by
  obtain ⟨keep, headers, saved⟩ := intact
  have cur := env.after keep
  obtain ⟨copy, restored⟩ :=
    frameAfterItem cur call (h.frame.1.mono h.subset) effects headers.2.2.2 saved
  obtain ⟨text, _⟩ := loaded.templates keep
  obtain ⟨truth, test, reserve⟩ := truthPrefix text (h.verifier.mono h.subset)
  obtain ⟨code, exec, span⟩ := returnPrefix text h.verifier
  have release := h.release
  rw [← releaseLocation] at release
  have image := keep.mapped release.2.2.1 release.1
  refine ⟨Eval.Numeric.ViaNew.mapped via truth test reserve, test, copy, ?_,
    ⟨Eval.Numeric.ViaNew.mapped via code exec (span.mono h.subset), exec, span⟩,
    ⟨Eval.Numeric.ViaNew.mapped via image release.2.1 (release.2.2.2.mono h.subset),
      release.2.1, release.2.2.2⟩,
    ⟨frames.1, h.frame.1⟩, frames.2.2.1, ⟨stack, link⟩, restored,
    cur.value.1, h.key, guardWord.trans cur.value.2.1⟩
  intro nz
  exact ⟨(env.status nz).1, h.frame.2 nz, (env.status nz).2.1, env.value.2.2.2.2 nz,
    alloc.1.apart ((h.frame.2 nz).mono h.subset)⟩

/-- The checked prefix and the completed OP_0 call supply all code
and data for the stack test, optional report and final release. -/
theorem Zero.cleanup (h : Zero p live remaining m bias sp guard canary r)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (stack : r 2 = sp + 720) (link : r 1 &&& ~~~1 = r 1)
    (call : EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 s)
    (intact : Intact r sp canary m s.mem)
    (via : ViaCopy p live response (bias + coreRV64EvalScriptBase) (child sp) fresh s t)
    (done : Success p live s.regs s.mem (child sp) fresh t) :
    Text.Mapped (bias + coreRV64VerifyScriptBase) truthCode t.mem ∧
    TextAccess p (bias + coreRV64VerifyScriptBase) truthCode.size ∧
    EmptyCopy t.mem sp ∧ StatusSlot p remaining sp guard fresh (r 15) ∧
    Cleanup p remaining (bias + coreRV64VerifyScriptBase) sp guard canary r t.mem :=
  h.cleanupWith loaded frames env stack link call intact via done.2.2.2.1
    done.2.2.2.2.2.2.outside
    (zeroRead call done (h.key.mono h.subset) h.copy.key.2.2.2.1 env.value.2.2)

end BtcLean.Impl.ISA.RV64.Verify
