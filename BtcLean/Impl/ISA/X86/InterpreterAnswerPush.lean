import BtcLean.Impl.ISA.X86.InterpreterAnswer
import BtcLean.Impl.ISA.X86.InterpreterAnswerCode

/-!
  # Pushing the answer of EQUAL on x86-64

  Checked claims:
  * `equalAnswered`: from the selection of the static vector to the check
    for EQUALVERIFY, a copy of the answer is added to the stack.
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

/-- A free place at the end of the stack is apart from a static vector. -/
theorem Stage.placeStatic (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (some : rows.length < cap) (static : StaticVector p H S base a b bytes) :
    Apart (nextPlace out rows, 24) (a, 24) := by
  obtain ⟨mem, part, -⟩ := nextPlace_inside h some
  exact (h.work.foreign (r := (a, 24)) static.owned (List.mem_append_left _ mem)).mono part

/-- The new block gets the byte. -/
private theorem answerStored {g : Nat → Word} (fixed : EvalFixed p H lib S base start fs E)
    (static : StaticVector p H S base (answerAt true) a (encodeBool true))
    (h : Stage H S base start E mine k u.mem n old room last out cap rows [(u.regs 0, 1)])
    (some : rows.length < cap) (site : CallSite E.sp fs g (evalEntry + 17952) u)
    (nonnull : u.regs 0 ≠ 0) (at_ : g 3 = nextPlace out rows) (from_ : g 14 = answerAt true)
    (size : g 15 = 1) (frame : g 5 = E.sp + 1840#64) (script : g 12 = E.script)
    (opcode : readLE u.mem (E.sp + 180#64) 4 = x)
    (next : ∀ v, EvalSite fs E (evalEntry + 18027) v → v.regs 13 = g 13 →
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
  obtain ⟨-, w, path, heap, keep, first, stop, more, pcW, tlsW, topW, frameW, scriptW, r13, end_,
    ended⟩ := equalStore (f := f) (fs := fsV) linked room' top (kept.2.1.trans frame)
      (kept.1.trans at_) (kept.2.2.2.2.1.trans from_) (kept.2.2.2.2.2.trans size) rfl vecAt readVec
      writeVec h.stack.last write away apart into static.read gap now.first now.last
      static.readBytes (awayB.mono_right fixed.inside)
      (awayB.mono_right fixed.frame.inside)
  have stage := h.answeredTrue fixed some nonnull static keep first stop more end_ ended
  refine .code path (next w ⟨pcW, topW, frameW.trans (kept.2.1.trans frame),
    scriptW.trans (kept.2.2.1.trans script), tlsW, path.direction.trans df⟩
    (r13.trans kept.2.2.2.1) ?_ stage)
  have slot := fixed.frame.slot 180#64 4 (by decide)
  have place := (nextPlace_apart h some).1.mono_right slot
  refine (more.read (Clear.apart (r := (E.sp + 180#64, 4)) (List.forall_mem_cons.mpr
    ⟨place.mono (vecField _), List.forall_mem_singleton.mpr (vec_opcode fixed)⟩))).trans ?_
  refine ((show Changes [(r 0, 1)] heap _ from storeLE_changes).read (Clear.apart
    (r := (E.sp + 180#64, 4)) (List.forall_mem_singleton.mpr (awayB.mono_right slot)))).trans ?_
  exact (keep.read (Clear.apart (r := (E.sp + 180#64, 4))
    (List.forall_mem_singleton.mpr place))).trans opcode

/-- The answer is on the stack. -/
theorem equalAnswered (answers : Answers p H S base) (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine (k + 1) u.mem n old room last out cap rows [])
    (some : rows.length < cap) (site : EvalSite fs E (evalEntry + 17872) u)
    (at_ : u.regs 3 = nextPlace out rows)
    (answer : (u.regs 13).truncate 8 = if bit then 1#8 else 0#8)
    (opcode : readLE u.mem (E.sp + 180#64) 4 = x)
    (next : ∀ v ptr, EvalSite fs E (evalEntry + 18027) v → v.regs 13 = u.regs 13 →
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
  obtain ⟨-, w, path, rest⟩ := equalPush (f := f) (fs := fsV) linked room' top frame at_ answer
    vecAt readVec writeVec h.stack.last h.stack.stop (nextPlace_ne h some) write away apart
    static.read gap now.first end_
  have dfW := path.direction.trans df
  refine .code path ?_
  cases bit
  · simp only [Bool.false_eq_true, ↓reduceIte] at rest
    obtain ⟨pcW, tlsW, topW, frameW, scriptW, r13, keep, first, last', stop, ended⟩ := rest
    refine next w 0 ⟨pcW, topW, frameW.trans frame, scriptW.trans script, tlsW, dfW⟩ r13 ?_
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
    exact answerStored fixed static stageV some siteV nonnull (by simpa [put_apply] using at_)
      (by simp [put_apply]) (by simp [put_apply]) (by simpa [put_apply] using frame)
      (by simpa [put_apply] using script) code
      fun z siteZ r13 codeZ stageZ => next z _ siteZ (by simpa [put_apply] using r13) codeZ stageZ

end BtcLean.Impl.ISA.X86.Interpreter
