import BtcLean.Impl.ISA.RV64.EvalSuffixResult
import BtcLean.Impl.ISA.RV64.EvalBadOpcode

/-!
  # The RV64 bad-opcode cleanup and linked return

  Checked claims:
  * The error branch reports a failed read and deletes the reader.
  * The interpreter returns false with all published items intact.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Suffix

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Verify (report)
open Sequence
open StackItems (Items)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {bias fn sp guard canary data stop cursor buf array : Word}
  {r : Nat → Word} {m : Memory} {t : State} {cap count : Nat}
  {program : List UInt8} {items : Items}

/-- The failed-read branch reports error 15, releases the reader at
its exact capacity and returns false with the whole stack still live. -/
theorem finish
    (setup : Setup p live m r bias fn sp guard canary data stop program)
    (state : Current p live (bias + coreRV64EvalScriptBase) sp guard canary stop r m
      items array count buf cap cursor t)
    (pc : t.pc = bias + coreRV64EvalScriptBase + 400)
    (bad : t.regs 10 = 0)
    (away : r 16 ≠ 0 → DisjointRead (sp + -112) 112 (r 16) 4)
    (cleanup : Releases p (Sequence.retained live sp items array count) response
      (bias + coreRV64EvalScriptBase) sp buf cap t) :
    let base := bias + coreRV64EvalScriptBase
    ∃ back, ViaDelete p (Sequence.retained live sp items array count) response
      base sp buf cap t back ∧
      Returns p back (fun u => Failed p live r sp array count items m u ∧
        readLE u.mem (sp + 208#64) 8 = cursor) := by
  obtain ⟨site, regs, heap⟩ := t
  dsimp only at pc bad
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
  have more : 0 + 1424 ≤ coreRV64EvalScript.size := by decide +kernel
  have prefixMap := region_mapped image 0 1424
  have prefixFetch := region_span text.exec.2 more
  rw [BitVec.add_zero, ← failureCode_eq] at prefixMap
  rw [BitVec.add_zero] at prefixFetch
  have ext : TextAccess p base failureCode.size := by
    rw [failureCode_eq]
    exact ⟨text.exec.1, prefixFetch⟩
  change regs 2 = sp at top
  obtain ⟨⟨addr, rs, mem⟩, path, loc, held, global, thread, no, cur, endAlt, eq⟩ :=
    recordFailedRead prefixMap (top.symm ▸ prog.access) (top.symm ▸ prog.aligned)
      bad (top.symm ▸ stable.alt) (top.symm ▸ stable.last) write ext
  dsimp only at loc held global thread no cur endAlt eq err top gp tp
  rw [err] at eq
  subst addr mem
  have fits : 0 + 1408 ≤ coreRV64EvalScript.size := by decide +kernel
  have mapped := region_mapped image 0 1408
  have ex := region_span text.exec.2 fits
  have code := retainedCaller items array count copy.reserved.image
    (writableApart copy.copy.write text.exec.2)
  have liveBody := region_span code fits
  rw [BitVec.add_zero] at mapped ex liveBody
  have bodyEx : TextAccess p base body.size := ⟨text.exec.1, ex⟩
  have safe (off : Word) (hi : off.toNat + 8 ≤ 1744) :
      readLE (report heap (r 16) 15) (sp + off) 8 = readLE heap (sp + off) 8 := by
    apply reportRead
    intro h
    simpa using (status h).2.field off.toNat 8 hi
  obtain ⟨rd, value, gap, sep, valid, expected, outside, apart⟩ := stable.check
  have intact : Canary p (report heap (r 16) 15) base sp guard canary r :=
    ⟨rd, (reportRead sep.2.2).trans value, gap, sep, valid,
      (reportRead apart.2.2).trans expected, outside, apart⟩
  have cell := copy.copy.cell.2.2
  rw [BitVec.add_assoc base] at cell
  obtain ⟨_, saved, same⟩ := stable.saved
  have bodyImage : Text.Mapped base body heap := mapped
  have retainedBody : Span (Sequence.retained live sp items array count) base body.size :=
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
  have kept := retainedCaller items array count setup.env.caller (belowReader _)
  exact ⟨back, via, before, final, trace, ret, step,
    returned state copy away link abi (ok.trans no) stable,
    (stable.read (kept.field 208 8 (by decide))).trans ((safe _ (by decide)).trans state.cur)⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload.Suffix
