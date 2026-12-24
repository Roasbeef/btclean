import BtcLean.Impl.ISA.RV64.EvalPayloadSequenceHeap

/-!
  # Advancing the represented RV64 stack by one item

  Checked claims:
  * After the depth check the real cursor selects the next read or cleanup.
  * The opcode position increases once, even with an inherited stack.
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

/-- The next location depends on whether any encoded bytes remain. -/
def nextPC (base : Word) (suffix : List UInt8) : Word :=
  if suffix = [] then base + 11122 else base + 372

/-- The depth test preserves the same caller, position and script end. -/
theorem Registers.held (state : Registers r sp stop n regs)
    (keep : Spare.Held regs t.regs) (active : t.regs 24 = -1) :
    Registers r sp stop n t.regs := by
  unfold Spare.Held at keep
  obtain ⟨⟨top, gp, tp, obj, script, err⟩, ver, idx, _, last⟩ := state
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, active, ?_⟩
  all_goals
    simp (disch := decide) only [keep, top, gp, tp, obj, script, err, ver, idx, last]

/-- The linked loop increments the current opcode index once,
independently of stack depth, and branches on the suffix length. -/
theorem advanceAt
    (setup : Context p live m r bias fn sp guard canary data stop program)
    (site : s.pc = bias + coreRV64EvalScriptBase + 508)
    (state : Registers r sp stop n s.regs) (limit : n < 1000) (zero : s.regs 21 = 0)
    (frame : Stable p live (bias + coreRV64EvalScriptBase) sp guard canary r m s.mem)
    (stack : Store p live s.mem (r 10) items array count buf cap)
    (vector : Output.Header s.mem (sp + 312) buf a (buf + word cap))
    (cur : readLE s.mem (sp + 208) 8 = cursor)
    (src : Source p live sp stop r m cursor suffix) (images : Images p live m s.mem) :
    let base := bias + coreRV64EvalScriptBase
    ∃ t, CheckedTrace p s t ∧ t.pc = nextPC base suffix ∧
      Position p live base sp guard canary stop r m items array count buf cap cursor t (n + 1) := by
  obtain ⟨pc, rs, heap⟩ := s
  dsimp only at site state zero cur frame stack images vector
  subst pc
  have prog := setup.prog
  have image := images prog.ready.text prog.ready.exec setup.copy.reserved.image
  obtain ⟨⟨top, gp, tp, obj, script, err⟩, ver, idx, active, last⟩ := state
  obtain ⟨regs, trace, pos, flag, keep⟩ :=
    advancePush (r := rs) (suffix := suffix) image prog.ready.exec (top.symm ▸ prog.access)
      (top.symm ▸ prog.aligned) (fun _ _ => rfl) active idx (by omega)
      (top.symm ▸ frame.depth) (by rw [top, cur, last]; exact src.after frame.prior)
  refine ⟨_, trace, rfl, ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, flag, ?_⟩,
    frame, stack, ⟨_, vector⟩, cur, images, ?_⟩⟩
  all_goals
    simp (disch := decide) only [keep, top, gp, tp, obj, script, err, ver, pos, last, zero]

/-- After the stack-size check, the linked increment and cursor branch
restore the invariant with one more item, or reach balanced cleanup. -/
theorem advance
    (setup : Setup p live m r bias fn sp guard canary data stop program)
    (site : s.pc = bias + coreRV64EvalScriptBase + 508)
    (state : Registers r sp stop n s.regs) (limit : n < 1000) (zero : s.regs 21 = 0)
    (frame : Stable p live (bias + coreRV64EvalScriptBase) sp guard canary r m s.mem)
    (stack : Store p live s.mem (r 10) items array count buf cap)
    (length : items.length = n + 1)
    (vector : Output.Header s.mem (sp + 312) buf a (buf + word cap))
    (cur : readLE s.mem (sp + 208) 8 = cursor)
    (src : Source p live sp stop r m cursor suffix) (images : Images p live m s.mem) :
    let base := bias + coreRV64EvalScriptBase
    ∃ t, CheckedTrace p s t ∧ t.pc = nextPC base suffix ∧
      Current p live base sp guard canary stop r m items array count buf cap cursor t := by
  obtain ⟨t, path, pc, h⟩ :=
    advanceAt setup.context site state limit zero frame stack vector cur src images
  rw [← length] at h
  exact ⟨t, path, pc, h.regs, h.frame, h.stack, h.vector, h.cur, h.images, h.version⟩

/-- The two checked insertion traces have the same continuation.
Only the growth route releases the previous allocation. -/
def Place (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base fn old array buf ptr : Word) (d count capacity n : Nat) (s t : State) : Prop :=
  ∃ inserted, (if d = count then
      capacity = 2 * d ∧ Full.Via p live response base fn old array buf ptr d n s inserted
    else
      capacity = count ∧ array = old ∧
      Span p.writable (s.regs 2 + -112) 112 ∧
      Spare.Via p (during live (s.regs 2)) response base fn (s.regs 2)
        old buf ptr count n s inserted) ∧
    CheckedTrace p inserted t

/-- Either checked insertion preserves all live executable bytes. -/
theorem Place.mapped {code : Array (BitVec 8)}
    (path : Place p live response base fn fresh array buf ptr j count k n s t)
    (image : Text.Mapped a code s.mem) (ex : TextAccess p a code.size)
    (span : Span live a code.size) : Text.Mapped a code t.mem := by
  obtain ⟨_, run, trace⟩ := path
  apply trace.mapped _ ex.2
  split at run
  · exact run.2.mapped image ex span
  exact run.2.2.2.mapped image ex (duringSpan span (writableApart run.2.2.1 ex.2))

end BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence
