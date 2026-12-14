import BtcLean.Impl.ISA.RV64.EvalPayloadExcessResult

/-!
  # The RV64 excess-depth cleanup and linked return

  Checked claims:
  * The 1001st item survives reader deletion and the interpreter returns false.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Excess

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Verify (report)
open Sequence
open StackItems (Items withItems withRegion Contents Owned)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp guard canary data stop cursor buf fresh ptr dest array addr a : Word}
  {r regs : Nat → Word} {m heap out : Memory} {s t u v : State} {cap count n k j : Nat}
  {token : Script.Token} {op : UInt8} {program tail rest suffix bytes : List UInt8}
  {items : Items} {tokens : List Script.Token}

/-- The stack-size branch reports error seven, releases the reader at
its exact capacity and returns false with the whole stack still live. -/
theorem finish
    (setup : Setup p live m r bias fn sp guard canary data stop program)
    (state : AtError p live (bias + coreRV64EvalScriptBase) sp guard canary stop r m
      items array buf cap cursor t)
    (pc : t.pc = bias + coreRV64EvalScriptBase + 5608)
    (away : r 16 ≠ 0 → DisjointRead (sp + -112) 112 (r 16) 4)
    (cleanup : Releases p (Sequence.retained live sp items array 1024) response
      (bias + coreRV64EvalScriptBase) sp buf cap t) :
    let base := bias + coreRV64EvalScriptBase
    ∃ back, ViaDelete p (Sequence.retained live sp items array 1024) response
      base sp buf cap t back ∧
      Returns p back (fun u => Failed p live r sp array items m u ∧
        readLE u.mem (sp + 208#64) 8 = cursor) := by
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
  have write : regs 19 ≠ 0 → DataAccess p.writable (regs 19) 4 := by
    change regs 19 = r 16 at err
    rw [err]
    exact fun h => (status h).1
  obtain ⟨⟨addr, rs, mem⟩, path, loc, held, global, thread, no, cur, endAlt, eq⟩ :=
    reportDepth image state.alt state.last write text.exec
  dsimp only at loc held global thread no cur endAlt eq err top gp tp
  rw [err] at eq
  subst addr mem
  have fits : 0 + 1408 ≤ coreRV64EvalScript.size := by decide +kernel
  have mapped := region_mapped image 0 1408
  have ex := region_span text.exec.2 fits
  have code := retainedCaller items array 1024 copy.reserved.image
    (writableApart copy.copy.write text.exec.2)
  have liveBody := region_span code fits
  rw [BitVec.add_zero] at mapped ex liveBody
  have bodyEx : TextAccess p base body.size := ⟨text.exec.1, ex⟩
  have safe (off : Word) (hi : off.toNat + 8 ≤ 1744) :
      readLE (report heap (r 16) 7) (sp + off) 8 = readLE heap (sp + off) 8 := by
    apply reportRead
    intro h
    simpa using (status h).2.field off.toNat 8 hi
  obtain ⟨rd, value, gap, sep, valid, expected, outside, apart⟩ := stable.check
  have intact : Canary p (report heap (r 16) 7) base sp guard canary r :=
    ⟨rd, (reportRead sep.2.2).trans value, gap, sep, valid,
      (reportRead apart.2.2).trans expected, outside, apart⟩
  have cell := copy.copy.cell.2.2
  rw [BitVec.add_assoc base] at cell
  obtain ⟨_, saved, same⟩ := stable.saved
  have bodyImage : Text.Mapped base body heap := mapped
  have retainedBody : Span (Sequence.retained live sp items array 1024) base body.size :=
    liveBody
  obtain ⟨back, via, before, final, trace, ret, step, link, abi, ok, stable⟩ :=
    returns_released path (path.mapped bodyImage bodyEx.2) bodyEx retainedBody
      (path.mapped del release.2.2.2) release.2.2 prog.access (callerAligned setup.env.aligned)
      (retainedCaller _ _ _ setup.env.caller (belowReader _)) prog.stack prog.link
      intact (retainedCaller _ _ _ copy.cell cell)
      (retainedCaller _ _ _ setup.env.key copy.copy.key.2.2.2.1) saved
      (fun off lo hi => (safe off hi).trans (same off lo hi))
      (held.trans top) (global.trans gp) (thread.trans tp) cur endAlt
      ((safe _ (by decide)).trans head.1)
      state.stack.reader.1.1 ((safe _ (by decide)).trans capacity) cleanup
  have kept := retainedCaller items array 1024 setup.env.caller (belowReader _)
  exact ⟨back, via, before, final, trace, ret, step,
    state.returned copy away link abi (ok.trans no) stable,
    (stable.read (kept.field 208 8 (by decide))).trans ((safe _ (by decide)).trans state.cur)⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload.Excess
