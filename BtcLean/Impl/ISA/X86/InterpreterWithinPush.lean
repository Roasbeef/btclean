import BtcLean.Impl.ISA.X86.InterpreterAnswerPush
import BtcLean.Impl.ISA.X86.InterpreterWithinPushCode

/-!
  # Pushing the answer of OP_WITHIN on x86-64

  Checked claims:
  * `withinAnswered`: from the selection of the static vector to the end of
    the handler, a copy of the answer is added to the stack.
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
  {base start : Memory} {fs old out a b : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k n room cap : Nat} {last bytes : List UInt8}
  {rows : List StackRow} {u : State} {post : State → Prop} {bit : Bool}

/-- A header with the first and the last address becomes the top. -/
private theorem answerEnded (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows
      (scriptBlocks b bytes.length))
    (some : rows.length < cap) (few : rows.length ≤ 8000510)
    (site : EvalSite fs E (evalEntry + 14692) u) (at_ : u.regs 3 = nextPlace out rows)
    (block : u.regs 1 = b) (size : u.regs 13 = word bytes.length)
    (begin_ : readLE u.mem (nextPlace out rows) 8 = b)
    (stop : readLE u.mem (nextPlace out rows + 16#64) 8 = b + word bytes.length)
    (null : bytes.length = 0 ↔ b = 0) (short : bytes.length ≤ 520)
    (data : ShaReply.argument u.mem b (word bytes.length) = bytes)
    (next : ∀ t, EvalSite fs E (evalEntry + 684) t → t.regs 13 = E.altLast →
      t.regs 15 = E.altFirst → t.regs 2 = word (rows.length + 1) →
      Stage H S base start E mine k t.mem n old room last out cap
        (rows ++ [⟨b, bytes.length, bytes⟩]) [] → Served p lib post t) :
    Served p lib post u := by
  obtain ⟨write, away, apart, readVec, writeVec⟩ := push_places fixed h some
  have slot := (nextPlace_apart h some).1.mono_right (fixed.frame.slot 56#64 8 (by decide))
  have awayVec : Apart (E.sp + 56#64, 8) (E.vec, 24) := fixed.apart.mono (E.slot _ _ (by decide))
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, ⟨pcT, tlsT, topT, frameT, scriptT⟩, r13, r15, r2, more, end_, ended⟩ :=
    withinEnd (f := f) (fs := fsV) (fixed.linked.work fixed.ses h.work)
      (fixed.frame.room fixed.ses (by decide)) top frame at_ block size
      (h.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])) readVec writeVec h.stack.first
      h.stack.last rfl (by omega) (h.cells (320#64, 8, E.altFirst) (by simp [EvalCall.cells]))
      (h.cells (328#64, 8, E.altLast) (by simp [EvalCall.cells])) write away apart awayVec slot.symm
  have clear {o : Word} (sep : SlotsApart (8#64, 8) (o, 8)) (fit : o.toNat + 8 ≤ 24) :
      Clear [(nextPlace out rows + 8#64, 8), (E.vec + 8#64, 8), (E.sp + 56#64, 8)]
        (nextPlace out rows + o) 8 := by
    have part : Part (nextPlace out rows + o, 8) (nextPlace out rows, 24) :=
      Part.at_ (s := (nextPlace out rows, 24)) o 8 fit
    exact Clear.apart (r := (nextPlace out rows + o, 8)) (List.forall_mem_cons.mpr
      ⟨sep.spots, List.forall_mem_cons.mpr ⟨((apart.mono part).mono_right (vecEnd E)).symm,
        List.forall_mem_singleton.mpr (slot.symm.mono_right part)⟩⟩)
  have clear0 := clear (o := 0#64) (by decide) (by decide)
  have clear16 := clear (o := 16#64) (by decide) (by decide)
  rw [BitVec.add_zero] at clear0
  have wide : Changes (pushRanges E out rows [(56#64, 8)]) m t.mem := by
    refine more.parts (List.forall_mem_cons.mpr ⟨⟨_, List.mem_cons_self,
      vecField (nextPlace out rows)⟩, List.forall_mem_cons.mpr
        ⟨⟨_, List.mem_cons_of_mem _ List.mem_cons_self, .refl⟩, List.forall_mem_singleton.mpr
          ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), .refl⟩⟩⟩)
  exact .code path (next t ⟨pcT, topT, frameT, scriptT.trans script, tlsT,
    path.direction.trans df⟩ r13 r15 r2 (Stage.publish (b := b) (c := bytes.length)
      (os := [(56#64, 8)]) (temp := []) fixed (by simpa using h) some wide (by decide) (by decide)
      (h.skipKept fixed some (os := [(56#64, 8)]) wide (by decide))
      ((more.read clear0).trans begin_) end_ ((more.read clear16).trans stop) rfl null short data
      ended))

/-- The new block gets the byte of the true answer. -/
private theorem withinStored {g : Nat → Word} (fixed : EvalFixed p H lib S base start fs E)
    (static : StaticVector p H S base (answerAt true) a (encodeBool true))
    (h : Stage H S base start E mine k u.mem n old room last out cap rows [(u.regs 0, 1)])
    (some : rows.length < cap) (few : rows.length ≤ 8000510)
    (site : CallSite E.sp fs g (evalEntry + 14639) u) (nonnull : u.regs 0 ≠ 0)
    (at_ : g 3 = nextPlace out rows) (from_ : g 13 = answerAt true) (size : g 14 = 1)
    (frame : g 5 = E.sp + 1840#64) (script : g 12 = E.script)
    (next : ∀ t, EvalSite fs E (evalEntry + 684) t → t.regs 13 = E.altLast →
      t.regs 15 = E.altFirst → t.regs 2 = word (rows.length + 1) →
      Stage H S base start E mine k t.mem n old room last out cap
        (rows ++ [⟨u.regs 0, 1, encodeBool true⟩]) [] → Served p lib post t) :
    Served p lib post u := by
  obtain ⟨write, -, -, -, -⟩ := push_places fixed h some
  have now := static.now h.work
  have into : UserSpan p.writable (u.regs 0) 1 := fixed.ses.writable h.work
    (r := (u.regs 0, 1)) ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _
      (by simp [stageBlocks])), .refl⟩ (show 1 < 2 ^ 47 by decide)
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, kept, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  rw [calleeSaved_all] at kept
  obtain ⟨-, w, path, heap, keep, first, stop, mem, ⟨pcW, tlsW, topW, frameW, scriptW⟩, r3, r1,
    r13⟩ := withinStore (f := f) (fs := fsV) (fixed.linked.work fixed.ses h.work)
      (fixed.frame.room fixed.ses (by decide)) top (kept.2.1.trans frame) (kept.1.trans at_) rfl
      (kept.2.2.2.1.trans from_) (kept.2.2.2.2.1.trans size) write into static.read
      (h.placeStatic some static) now.first now.last static.readBytes
  have staged := h.placed (os := []) fixed some keep (by simp) (by simp)
  have byte : Changes ((r 0, 1) :: spots E.sp []) heap w.mem :=
    mem ▸ .store (off := 0) List.mem_cons_self (by decide) (by simp) _ _
  have parts : ∀ q ∈ (r 0, 1) :: spots E.sp [], Part q S ∨ q ∈ [((r 0 : Word), 1)] := by
    simp [spots]
  have keep0 := staged.placeRead some byte parts 0#64 8 (by decide)
  have keep16 := staged.placeRead some byte parts 16#64 8 (by decide)
  rw [BitVec.add_zero] at keep0
  have filled := staged.fill (os := []) fixed byte (by simp) (by simp)
  refine .code path (answerEnded (b := r 0) (bytes := encodeBool true) fixed
    (by simpa [scriptBlocks, encodeBool] using filled) some few ⟨pcW, topW, frameW,
      scriptW.trans (kept.2.2.1.trans script), tlsW, path.direction.trans df⟩ r3 r1 r13
    (keep0.trans first) (keep16.trans stop)
    ⟨fun eq => absurd eq (by decide), fun eq => absurd eq nonnull⟩ (by decide) ?_ next)
  rw [mem]
  exact copied_byte rfl (static.now staged.work).data

/-- The answer is on the stack. -/
theorem withinAnswered (answers : Answers p H S base) (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine (k + 1) u.mem n old room last out cap rows [])
    (some : rows.length < cap) (few : rows.length ≤ 8000510)
    (site : EvalSite fs E (evalEntry + 14558) u) (at_ : u.regs 3 = nextPlace out rows)
    (answer : (u.regs 13).truncate 8 = if bit then 1#8 else 0#8)
    (next : ∀ t ptr, EvalSite fs E (evalEntry + 684) t → t.regs 13 = E.altLast →
      t.regs 15 = E.altFirst → t.regs 2 = word (rows.length + 1) →
      Stage H S base start E mine k t.mem n old room last out cap
        (rows ++ [⟨ptr, answerSize bit, encodeBool bit⟩]) [] → Served p lib post t) :
    Served p lib post u := by
  obtain ⟨write, -, -, readVec, -⟩ := push_places fixed h some
  obtain ⟨a, static⟩ := answers bit
  have now := static.now h.work
  have end_ := now.last
  rw [answer_length] at end_
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, w, path, rest⟩ := withinSelect (f := f) (fs := fsV)
    (fixed.linked.work fixed.ses h.work) (fixed.frame.room fixed.ses (by decide)) top frame at_
    answer (h.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])) readVec h.stack.stop
    (nextPlace_ne h some) write static.read (h.placeStatic some static) now.first end_
  have dfW := path.direction.trans df
  refine .code path ?_
  cases bit
  · simp only [Bool.false_eq_true, ↓reduceIte] at rest
    obtain ⟨⟨pcW, tlsW, topW, frameW, scriptW⟩, r3, r1, r13, keep, first, stop⟩ := rest
    have staged := (h.fewer (j := 1)).placed (os := []) fixed some keep (by simp) (by simp)
    exact answerEnded (b := 0) (bytes := encodeBool false) fixed
      (by simpa [scriptBlocks, encodeBool] using staged) some few
      ⟨pcW, topW, frameW, scriptW.trans script, tlsW, dfW⟩ r3 r1 r13 first
      (by simpa [word, encodeBool] using stop) (by simp [encodeBool]) (by decide)
      (by simp [ShaReply.argument, word, encodeBool]) fun t => next t 0
  · simp only [↓reduceIte] at rest
    obtain ⟨heap, g, keep, call, count, g3, g5, g12, g13, g14⟩ := rest
    have staged := h.placed (os := []) fixed some keep (by simp) (by simp)
    have stage := staged.changes fixed (link_changes call) (by decide) (by decide)
    exact stage.create fixed call dfW (by decide) count (by decide) (by decide)
      fun v siteV nonnull _ stageV => withinStored fixed static stageV some few siteV nonnull g3
        g13 g14 g5 (g12.trans script) fun t => next t _

end BtcLean.Impl.ISA.X86.Interpreter
