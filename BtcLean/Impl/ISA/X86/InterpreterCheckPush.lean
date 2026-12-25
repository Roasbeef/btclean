import BtcLean.Impl.ISA.X86.InterpreterAnswerPush
import BtcLean.Impl.ISA.X86.InterpreterCheckPushCode

/-!
  # Pushing the answer of CHECKSIG on x86-64

  Checked claims:
  * `checkAnswered`: from the selection of the static vector to the end of
    the copy, the decision in the frame is added to the stack.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script.Interpreter (encodeBool)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs old out a b x : Word} {E : EvalCall}
  {mine temp : List (Word × Nat)} {k n room cap : Nat} {last bytes : List UInt8}
  {rows : List StackRow} {u : State} {post : State → Prop} {bit : Bool}

/-- The new block gets the byte. -/
private theorem checkStored {g : Nat → Word} (fixed : EvalFixed p H lib S base start fs E)
    (static : StaticVector p H S base (answerAt true) a (encodeBool true))
    (h : Stage H S base start E mine k u.mem n old room last out cap rows [(u.regs 0, 1)])
    (some : rows.length < cap) (site : CallSite E.sp fs g (evalEntry + 13923) u)
    (nonnull : u.regs 0 ≠ 0) (at_ : g 3 = nextPlace out rows) (from_ : g 13 = answerAt true)
    (size : g 15 = 1) (yes : g 14 = 1) (frame : g 5 = E.sp + 1840#64) (script : g 12 = E.script)
    (opcode : readLE u.mem (E.sp + 180#64) 4 = x)
    (next : ∀ v, EvalSite fs E (evalEntry + 13999) v → v.regs 14 = 1 →
      readLE v.mem (E.sp + 180#64) 4 = x →
      Stage H S base start E mine k v.mem n old room last out cap
        (rows ++ [⟨u.regs 0, 1, encodeBool true⟩]) [] → Served p lib post v) :
    Served p lib post u := by
  have room' := fixed.frame.room fixed.ses (by decide)
  have linked := fixed.linked.work fixed.ses h.work
  have vecAt : readLE u.mem (E.sp + 160#64) 8 = E.vec :=
    h.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
  obtain ⟨write, away, apart, readVec, writeVec⟩ := push_places fixed h some
  have now := static.now h.work
  have gap := h.placeStatic some static
  have into : UserSpan p.writable (u.regs 0) 1 := fixed.ses.writable h.work
    (r := (u.regs 0, 1)) ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _
      (by simp [stageBlocks])), .refl⟩ (show 1 < 2 ^ 47 by decide)
  have awayB := h.tempAway (r := (u.regs 0, 1)) (by simp)
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, kept, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  rw [calleeSaved_all] at kept
  obtain ⟨-, w, path, heap, keep, first, stop, more, pcW, tlsW, topW, frameW, scriptW, r14,
    end_, ended⟩ := checkStore (f := f) (fs := fsV) linked room' top (kept.2.1.trans frame)
      (kept.1.trans at_) (kept.2.2.2.1.trans from_) (kept.2.2.2.2.2.trans size) rfl vecAt readVec
      writeVec h.stack.last write away apart into static.read gap now.first now.last
      static.readBytes (awayB.mono_right fixed.inside)
      (awayB.mono_right fixed.frame.inside)
  have stage := h.answeredTrue fixed some nonnull static keep first stop more end_ ended
  refine .code path (next w ⟨pcW, topW, frameW.trans (kept.2.1.trans frame),
    scriptW.trans (kept.2.2.1.trans script), tlsW, path.direction.trans df⟩
    (r14.trans (kept.2.2.2.2.1.trans yes)) ?_ stage)
  have slot := fixed.frame.slot 180#64 4 (by decide)
  have place := (nextPlace_apart h some).1.mono_right slot
  refine (more.read (Clear.apart (r := (E.sp + 180#64, 4)) (List.forall_mem_cons.mpr
    ⟨place.mono (vecField _), List.forall_mem_singleton.mpr (vec_opcode fixed)⟩))).trans ?_
  refine ((show Changes [(r 0, 1)] heap _ from storeLE_changes).read (Clear.apart
    (r := (E.sp + 180#64, 4)) (List.forall_mem_singleton.mpr (awayB.mono_right slot)))).trans ?_
  exact (keep.read (Clear.apart (r := (E.sp + 180#64, 4))
    (List.forall_mem_singleton.mpr place))).trans opcode

/-- The answer is on the stack and in R14. -/
theorem checkAnswered (answers : Answers p H S base) (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine (k + 1) u.mem n old room last out cap rows [])
    (some : rows.length < cap) (site : EvalSite fs E (evalEntry + 13834) u)
    (at_ : u.regs 3 = nextPlace out rows)
    (answer : readLE u.mem (E.sp + 178#64) 1 = if bit then 1#64 else 0#64)
    (opcode : readLE u.mem (E.sp + 180#64) 4 = x)
    (next : ∀ v ptr, EvalSite fs E (evalEntry + 13999) v →
      v.regs 14 = (if bit then 1#64 else 0#64) →
      readLE v.mem (E.sp + 180#64) 4 = x →
      Stage H S base start E mine k v.mem n old room last out cap
        (rows ++ [⟨ptr, answerSize bit, encodeBool bit⟩]) [] → Served p lib post v) :
    Served p lib post u := by
  have room' := fixed.frame.room fixed.ses (by decide)
  have linked := fixed.linked.work fixed.ses h.work
  have vecAt : readLE u.mem (E.sp + 160#64) 8 = E.vec :=
    h.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
  obtain ⟨write, away, apart, readVec, writeVec⟩ := push_places fixed h some
  obtain ⟨a, static⟩ := answers bit
  have now := static.now h.work
  have gap := h.placeStatic some static
  have end_ := now.last
  rw [answer_length] at end_
  have place := (nextPlace_apart h some).1.mono_right (fixed.frame.slot 180#64 4 (by decide))
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, w, path, rest⟩ := checkPush (f := f) (fs := fsV) linked room' top frame at_ answer
    vecAt readVec writeVec h.stack.last h.stack.stop (nextPlace_ne h some) write away apart
    static.read gap now.first end_
  have dfW := path.direction.trans df
  refine .code path ?_
  cases bit
  · simp only [Bool.false_eq_true, ↓reduceIte] at rest
    obtain ⟨pcW, tlsW, topW, frameW, scriptW, r14, keep, first, last', stop, ended⟩ := rest
    refine next w 0 ⟨pcW, topW, frameW.trans frame, scriptW.trans script, tlsW, dfW⟩ r14 ?_
      ((h.fewer (j := 1)).answeredFalse fixed some keep first last' stop ended)
    exact (keep.read (Clear.apart (r := (E.sp + 180#64, 4)) (List.forall_mem_cons.mpr
      ⟨place, List.forall_mem_singleton.mpr (vec_opcode fixed)⟩))).trans opcode
  · simp only [↓reduceIte] at rest
    obtain ⟨heap, keep, call, count⟩ := rest
    have link := link_changes call
    have staged := h.placed (os := []) fixed some keep (by simp) (by simp)
    have stage := staged.changes fixed link (by decide) (by decide)
    refine stage.create fixed call dfW (by decide) count (by decide) (by decide)
      fun v siteV nonnull keepV stageV => ?_
    have code : readLE v.mem (E.sp + 180#64) 4 = x := by
      refine (stage.opcode fixed keepV (List.forall_mem_singleton.mpr below_opcode)).trans ?_
      refine (link.read (Clear.apart (r := (E.sp + 180#64, 4)) link_opcode)).trans ?_
      exact (keep.read (Clear.apart (r := (E.sp + 180#64, 4))
        (List.forall_mem_singleton.mpr place))).trans opcode
    exact checkStored fixed static stageV some siteV nonnull (by simpa [put_apply] using at_)
      (by simp [put_apply]) (by simp [put_apply]) (by simp [put_apply])
      (by simpa [put_apply] using frame) (by simpa [put_apply] using script) code
      fun z siteZ yes codeZ stageZ => next z _ siteZ yes codeZ stageZ

end BtcLean.Impl.ISA.X86.Interpreter
