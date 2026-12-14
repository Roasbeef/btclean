import BtcLean.Impl.ISA.RV64.EvalPayloadSequenceResult

/-!
  # Balanced RV64 push sequences release their reader and return

  Checked claims:
  * The reader is deleted at its capacity and the linked return restores the caller.
  * The status, full chronological stack and protected external reads survive.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items withItems withRegion Contents Owned)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp guard canary data stop cursor buf fresh ptr dest array addr a : Word}
  {r regs : Nat → Word} {m heap out : Memory} {s t u v : State} {cap count n k j : Nat}
  {token : Script.Token} {op : UInt8} {program tail rest suffix bytes : List UInt8}
  {items : Items} {tokens : List Script.Token}

/-- Balanced exhaustion releases the reader at its actual capacity
and returns the stack, including inherited entries. -/
theorem finishAt
    (setup : Context p live m r bias fn sp guard canary data stop program)
    (state : Position p live (bias + coreRV64EvalScriptBase) sp guard canary stop r m
      items array count buf cap stop t j)
    (pc : t.pc = bias + coreRV64EvalScriptBase + 11122)
    (cleanup : Releases p (retained live sp items array count) response
      (bias + coreRV64EvalScriptBase) sp buf cap t) :
    let base := bias + coreRV64EvalScriptBase
    ∃ back, ViaDelete p (retained live sp items array count) response base sp buf cap t back ∧
      Returns p back (Success p live r sp array count items m) := by
  obtain ⟨site, regs, heap⟩ := t
  dsimp only at pc
  subst site
  let base := bias + coreRV64EvalScriptBase
  have prog := setup.prog
  have stable : Stable p live base sp guard canary r m heap := state.frame
  have images : Images p live m heap := state.images
  have copy := setup.copy
  have text := prog.ready
  have image := images text.text text.exec copy.reserved.image
  have release := setup.env.release
  rw [deleteAt] at release
  have del := images release.2.1 release.2.2 release.1
  obtain ⟨top, gp, tp, _, _, err⟩ := state.regs.1
  obtain ⟨_, head⟩ := state.vector
  have capacity := head.2.2
  rw [BitVec.add_assoc sp] at capacity
  have status := prog.outputs.2.2
  obtain ⟨rs, path, held, global, thread, yes, cur, endAlt⟩ :=
    successReady (regs := regs) image text.exec prog.access prog.aligned stable.alt
      stable.last status top gp tp err
  have fits : 0 + 1408 ≤ coreRV64EvalScript.size := by decide +kernel
  have mapped := region_mapped image 0 1408
  have ex := region_span text.exec.2 fits
  have code := retainedCaller items array count copy.reserved.image
    (writableApart copy.copy.write text.exec.2)
  have liveBody := region_span code fits
  rw [BitVec.add_zero] at mapped ex liveBody
  have bodyEx : TextAccess p base body.size := ⟨text.exec.1, ex⟩
  have safe (off : Word) (hi : off.toNat + 8 ≤ 1744) :
      readLE (clearError (r 16) heap) (sp + off) 8 = readLE heap (sp + off) 8 := by
    apply clearError_read
    intro h
    simpa using (status h).2.field off.toNat 8 hi
  obtain ⟨rd, value, gap, sep, valid, expected, outside, apart⟩ := stable.check
  have intact : Canary p (clearError (r 16) heap) base sp guard canary r :=
    ⟨rd, (clearError_read sep.2.2).trans value, gap, sep, valid,
      (clearError_read apart.2.2).trans expected, outside, apart⟩
  have cell := copy.copy.cell.2.2
  rw [BitVec.add_assoc base] at cell
  obtain ⟨_, saved, same⟩ := stable.saved
  have bodyImage : Text.Mapped base body heap := mapped
  have retainedBody : Span (retained live sp items array count) base body.size := liveBody
  obtain ⟨back, via, before, final, trace, ret, step, link, abi, ok, stable⟩ :=
    returns_released path (path.mapped bodyImage bodyEx.2) bodyEx retainedBody
      (path.mapped del release.2.2.2) release.2.2 prog.access (callerAligned setup.env.aligned)
      (retainedCaller _ _ _ setup.env.caller (belowReader _)) prog.stack prog.link
      intact (retainedCaller _ _ _ copy.cell cell)
      (retainedCaller _ _ _ setup.env.key copy.copy.key.2.2.2.1) saved
      (fun off lo hi => (safe off hi).trans (same off lo hi))
      held global thread cur endAlt ((safe _ (by decide)).trans head.1)
      state.stack.reader.1.1 ((safe _ (by decide)).trans capacity) cleanup
  exact ⟨back, via, before, final, trace, ret, step,
    state.returned copy link abi (ok.trans yes) stable⟩

/-- Once the checked loop reaches balanced exhaustion, the interpreter
records success, releases the temporary reader at its actual capacity
and returns with the caller's stack and all payload allocations. -/
theorem finish
    (setup : Setup p live m r bias fn sp guard canary data stop program)
    (state : Current p live (bias + coreRV64EvalScriptBase) sp guard canary stop r m
      items array count buf cap stop t)
    (pc : t.pc = bias + coreRV64EvalScriptBase + 11122)
    (cleanup : Releases p (retained live sp items array count) response
      (bias + coreRV64EvalScriptBase) sp buf cap t) :
    let base := bias + coreRV64EvalScriptBase
    ∃ back, ViaDelete p (retained live sp items array count) response base sp buf cap t back ∧
      Returns p back (Success p live r sp array count items m) :=
  finishAt setup.context state.position pc cleanup

end BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence
