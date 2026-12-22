import BtcLean.Impl.ISA.RV64.EvalInitialLayout

/-!
  # The RV64 key push returns to the cursor check

  Checked claims:
  * The checked cursor branch advances once and preserves every null slot.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Initial

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items)
open Sequence

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop}
  {base bias fn sp guard canary data stop cursor buf array a : Word} {r regs : Nat → Word}
  {m heap : Memory} {s t : State} {cap count n : Nat} {program suffix : List UInt8}
  {items : Items}

/-- After a full push the linked cursor test advances the opcode
position and retains the entire stack and reader. -/
theorem advanceSlots
    (setup : Context p live m r bias fn sp guard canary data stop program)
    (site : s.pc = bias + coreRV64EvalScriptBase + 508)
    (state : Registers r sp stop n s.regs) (limit : n < 1000)
    (frame : Stable p live (bias + coreRV64EvalScriptBase) sp guard canary r m s.mem)
    (stack : Slots p live s.mem (r 10) items array count buf cap)
    (vector : Output.Header s.mem (sp + 312) buf a (buf + word cap))
    (cur : readLE s.mem (sp + 208) 8 = cursor)
    (src : Source p live sp stop r m cursor suffix) (images : Images p live m s.mem) :
    let base := bias + coreRV64EvalScriptBase
    ∃ t, CheckedTrace p s t ∧ t.pc = nextPC base suffix ∧
      Loop p live base sp guard canary stop r m items array count buf cap cursor t (n + 1) := by
  obtain ⟨pc, rs, heap⟩ := s
  dsimp only at site state cur frame stack images vector
  subst pc
  have prog := setup.prog
  have image := images prog.ready.text prog.ready.exec setup.copy.reserved.image
  obtain ⟨⟨top, gp, tp, obj, script, err⟩, ver, idx, active, last⟩ := state
  obtain ⟨regs, trace, pos, flag, keep⟩ :=
    advancePush (r := rs) (suffix := suffix) image prog.ready.exec (top.symm ▸ prog.access)
      (top.symm ▸ prog.aligned) (fun _ _ => rfl) active idx (by omega)
      (top.symm ▸ frame.depth) (by rw [top, cur, last]; exact src.after frame.prior)
  refine ⟨_, trace, rfl, ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, flag, ?_⟩,
    frame, stack, ⟨_, vector⟩, cur, images⟩⟩
  all_goals
    simp (disch := decide) only [keep, top, gp, tp, obj, script, err, ver, pos, last]

end BtcLean.Impl.ISA.RV64.Eval.Payload.Initial
