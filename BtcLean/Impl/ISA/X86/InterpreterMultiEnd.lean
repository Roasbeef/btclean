import BtcLean.Impl.ISA.X86.InterpreterHelperCall
import BtcLean.Impl.ISA.X86.InterpreterMultiClean
import BtcLean.Impl.ISA.X86.InterpreterFailing
import BtcLean.Impl.ISA.X86.InterpreterMultiEndCode

/-!
  # The end of OP_CHECKMULTISIG on x86-64

  After the operands only one element is left, which the rule about dummy
  elements may want to be empty. It is replaced by the answer. The verifying
  form removes the answer again. Then the copy of the script code is
  released, also after an error.

  Checked claims:
  * A dummy element that is not empty fails with the status for it.
  * A false answer to the verifying form fails with its own status.
  * In all other cases the next opcode sees the stack of the reference.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter.Multi

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script.Interpreter (encodeBool)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs data old out back a : Word} {E : EvalCall}
  {mine temp : List (Word × Nat)} {k n i j c cap room outCap : Nat} {code last : List UInt8}
  {rows : List StackRow} {row : StackRow} {q g : Nat → Word} {u : State} {post : State → Prop}
  {flags : Script.Flags} {verify ok : Bool}

/-- A temporary block is released by the free function. -/
theorem _root_.BtcLean.Impl.ISA.X86.Interpreter.Stage.free
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k u.mem n old room last out outCap rows ((a, j) :: temp))
    (call : Calling E.sp fs g m (HeapService.free).base back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (block : u.regs 7 = a)
    (next : ∀ v, CallSite E.sp fs g back v → H.Keeps [(a, j), callRange E.sp] u.mem v.mem →
      Stage H S base start E mine k v.mem n old room last out outCap rows temp →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨news, trail, own⟩ := h.trail
  have order : (stageBlocks old room out outCap rows ((a, j) :: temp) ++ mine).Perm
      ((a, j) :: (stageBlocks old room out outCap rows temp ++ mine)) := by
    have := List.perm_middle (a := (a, j)) (l₁ := scriptBlocks old room ++
      stackBlocks out outCap rows) (l₂ := temp ++ mine)
    simpa only [stageBlocks, List.append_assoc, List.cons_append] using this
  have work := h.work.perm order
  have named : (a, j) ∈ stageBlocks old room out outCap rows ((a, j) :: temp) := by
    simp [stageBlocks]
  refine CheckSig.giveBack fixed.ses fixed.frame (by decide) (by decide) call df user work trail
    ⟨E.range, List.mem_cons_self, E.slot _ _ (by decide)⟩
    ⟨_, List.mem_append_right _ (own _ named), .refl⟩ block
    fun v site effect work' trail => next v site effect.keeps ?_
  have away := h.away (fixed.frame.slot 18446744073709547512#64 4096 (by decide))
  have apart := (List.pairwise_cons.mp work.apart).1
  have outer : Apart (a, j) S := work.away _ List.mem_cons_self
  refine h.after fixed effect.keeps (List.forall_mem_cons.mpr ⟨fun z mem => outer.mono_right
      ((E.slots stageSlots_fit z mem).trans fixed.frame.inside),
      spots_apart (os := [(18446744073709547512#64, 4096)]) (by decide)⟩)
    (List.forall_mem_cons.mpr ⟨outer.mono_right fixed.inside,
      List.forall_mem_singleton.mpr (fixed.apart.mono (E.slot _ _ (by decide)))⟩)
    (List.forall_mem_cons.mpr ⟨h.stack.apartFront fun b mem => apart b (by simp [stageBlocks, mem]),
      List.forall_mem_singleton.mpr away.1⟩)
    (List.forall_mem_cons.mpr ⟨fun b mem => apart b (List.mem_append_left _ (mem_stageBlocks mem)),
      List.forall_mem_singleton.mpr fun b mem => away.2 b (mem_stageBlocks mem)⟩)
    work' ⟨news, trail, fun b mem => own b ?_⟩
  simp only [stageBlocks, List.mem_append, List.mem_cons] at mem ⊢
  tauto

/-- What the release needs to know about the copy of the script code. -/
structure Copied (m : Memory) (E : EvalCall) (data : Word) (cap c : Nat) : Prop where
  /-- The size field. -/
  field : readLE m (E.sp + 1052#64) 4 = word (sizeField cap c)
  /-- A script in the object is short. -/
  inline : cap = 0 → c ≤ 28
  /-- The size is a positive 32-bit number. -/
  small : c < 2 ^ 31
  /-- The pointer to a block. -/
  ptr : cap ≠ 0 → readLE m (E.sp + 1024#64) 8 = data

/-- The script object has these fields. -/
theorem Copied.of (h : HeapScript m (E.sp + 1024#64) data cap code) :
    Copied m E data cap code.length := by
  have field := h.field
  rw [BitVec.add_assoc] at field
  refine ⟨field, fun none => ?_, h.short, fun some => ?_⟩
  · rcases h.form with ⟨le, -⟩ | ⟨some, -⟩
    · exact le
    · omega
  · rcases h.form with ⟨-, -, none, -⟩ | ⟨-, block⟩
    · exact absurd none some
    · exact block.ptr

/-- Steps that keep the frame keep them. -/
theorem Copied.same (h : Copied m E data cap c)
    (same : ∀ o i, Above o i → readLE heap (E.sp + o) i = readLE m (E.sp + o) i) :
    Copied heap E data cap c :=
  ⟨(same _ _ (by decide)).trans h.field, h.inline, h.small,
    fun some => (same _ _ (by decide)).trans (h.ptr some)⟩

/-- A successful end releases the copy and goes on with the next opcode. -/
theorem releasePhase (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k u.mem n old room last out outCap rows
      (scriptBlocks data cap))
    (copied : Copied u.mem E data cap c) (site : EvalSite fs E (evalEntry + 16633) u)
    (next : Going p H lib post S base start fs E mine k n (stackItems rows)) :
    Served p lib post u := by
  have room' := fixed.frame.room fixed.ses (by decide)
  have linked := fixed.linked.work fixed.ses h.work
  obtain ⟨pc, r, f, m0, fs0⟩ := u
  obtain ⟨rfl, top, frame, script, rfl, df⟩ := site
  dsimp only at *
  obtain ⟨-, t, path, state⟩ := release (f := f) (fs := fs0) linked room' top frame copied.field
    copied.inline copied.small copied.ptr
  have df1 := path.direction.trans df
  refine .code path ?_
  by_cases none : cap = 0
  · rw [ite_eq_left none] at state
    subst none
    obtain ⟨pc, tls, regs, mem⟩ := state
    rw [scriptBlocks_none, ← mem] at h
    exact next t old room last out outCap rows ⟨pc, regs ▸ top, regs ▸ frame, regs ▸ script, tls,
      df1⟩ rfl h
  rw [ite_eq_right none] at state
  obtain ⟨call, block⟩ := state
  rw [blocks_some none] at h
  have stage := h.changes fixed (link_changes call) (by decide) (by decide)
  refine stage.free fixed call df1 (by decide) block fun v site keep stage => ?_
  have linked2 := fixed.linked.work fixed.ses stage.work
  have kept := calleeSaved_all.mp site.kept
  obtain ⟨pc, r2, f2, m2, fs2⟩ := v
  obtain ⟨rfl, top2, -, rfl, df2⟩ := site
  dsimp only at *
  obtain ⟨-, w, path2, pc, tls, mem, regs⟩ := released (r := r2) (f := f2) (fs := fs2) linked2
  exact .code path2 (next w old room last out outCap rows ⟨pc, regs ▸ top2,
    regs ▸ kept.2.1.trans frame, regs ▸ kept.2.2.1.trans script, tls, path2.direction.trans df2⟩ rfl
    (mem ▸ stage))

/-- An error releases it as well. -/
theorem failPhase (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k u.mem n old room last out outCap rows
      (scriptBlocks data cap))
    (copied : Copied u.mem E data cap c) (site : EvalSite fs E (evalEntry + 16726) u)
    (low : (u.regs 14).truncate 8 = 0#8) (status : readLE u.mem E.err 4 = word i)
    (next : Failing p H lib post S base start fs E mine k i) : Served p lib post u := by
  have room' := fixed.frame.room fixed.ses (by decide)
  have linked := fixed.linked.work fixed.ses h.work
  have leave (v : State) (site : EvalSite fs E (evalEntry + 16735) v)
      (low : (v.regs 14).truncate 8 = 0#8) (status : readLE v.mem E.err 4 = word i)
      (h : Stage H S base start E mine k v.mem n old room last out outCap rows []) :
      Served p lib post v := by
    have linked := fixed.linked.work fixed.ses h.work
    have altAt := h.cells (320#64, 8, E.altFirst) (by simp [EvalCall.cells])
    have altEnd := h.cells (328#64, 8, E.altLast) (by simp [EvalCall.cells])
    obtain ⟨pc, r, f, m0, fs0⟩ := v
    obtain ⟨rfl, top, frame, script, rfl, df⟩ := site
    dsimp only at *
    obtain ⟨-, t, path, pc, tls, mem, r13, r15, same⟩ := failed (f := f) (fs := fs0) linked room'
      frame altAt altEnd
    exact .code path (next t n old room last out outCap rows ⟨pc, (same 4 (by simp)).trans top,
      (same 5 (by simp)).trans frame, (same 12 (by simp)).trans script, tls,
      path.direction.trans df⟩ r13 r15 (by rw [same 14 (by simp)]; exact low) (mem ▸ status)
      (mem ▸ h))
  obtain ⟨pc, r, f, m0, fs0⟩ := u
  obtain ⟨rfl, top, frame, script, rfl, df⟩ := site
  dsimp only at *
  obtain ⟨-, t, path, state⟩ := failedFree (f := f) (fs := fs0) linked room' top frame copied.field
    copied.inline copied.small copied.ptr
  have df1 := path.direction.trans df
  refine .code path ?_
  by_cases none : cap = 0
  · rw [ite_eq_left none] at state
    subst none
    obtain ⟨pc, tls, regs, mem⟩ := state
    rw [scriptBlocks_none, ← mem] at h
    exact leave t ⟨pc, regs ▸ top, regs ▸ frame, regs ▸ script, tls, df1⟩ (regs ▸ low)
      (mem ▸ status) h
  rw [ite_eq_right none] at state
  obtain ⟨call, block⟩ := state
  rw [blocks_some none] at h
  have link := link_changes call
  have stage := h.changes fixed link (by decide) (by decide)
  have errGap {o : Word} {j : Nat} (fit : (o + 65760#64).toNat + j ≤ 67616) :
      Apart (E.sp + o, j) (E.err, 4) := fixed.errApart.mono (E.slot o j fit)
  have status1 : readLE t.mem E.err 4 = word i := (link.read (Clear.apart (r := (E.err, 4))
    (List.forall_mem_singleton.mpr (errGap (by decide))))).trans status
  refine stage.free fixed call df1 (by decide) block fun v site keep stage2 => ?_
  have status2 : readLE v.mem E.err 4 = word i := (keep.read (stage.work.owned (r := (E.err, 4))
    ⟨S, List.mem_cons_self, fixed.errInside⟩) (Clear.apart (r := (E.err, 4))
      (List.forall_mem_cons.mpr ⟨(stage.tempAway (r := (data, cap)) (by simp)).mono_right
        fixed.errInside, List.forall_mem_singleton.mpr (errGap (by decide))⟩))).trans status1
  have linked2 := fixed.linked.work fixed.ses stage2.work
  have kept := calleeSaved_all.mp site.kept
  obtain ⟨pc, r2, f2, m2, fs2⟩ := v
  obtain ⟨rfl, top2, -, rfl, df2⟩ := site
  dsimp only at *
  obtain ⟨-, w, path2, pc, tls, mem, regs⟩ := failedBack (r := r2) (f := f2) (fs := fs2) linked2
  exact .code path2 (leave w ⟨pc, regs ▸ top2, regs ▸ kept.2.1.trans frame,
    regs ▸ kept.2.2.1.trans script, tls, path2.direction.trans df2⟩
    (by rw [regs, kept.2.2.2.2.1]; exact low) (mem ▸ status2) (mem ▸ stage2))

/-- What follows the end of the opcode for an answer of the matching loop. -/
def Ending (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base start : Memory) (fs : Word) (E : EvalCall)
    (mine : List (Word × Nat)) (k n : Nat) (verify ok : Bool) (rest : List (List UInt8)) : Prop :=
  if verify then
    if ok then Going p H lib post S base start fs E mine k n rest
    else Failing p H lib post S base start fs E mine k 12
  else Going p H lib post S base start fs E mine k n (encodeBool ok :: rest)

/-- The dummy element is replaced by the answer. -/
private theorem answerPhase (helpers : StackHelpers p base) (answers : Answers p H S base)
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine (k + 1) u.mem n old room last out outCap (rows ++ [row])
      (scriptBlocks data cap))
    (copied : Copied u.mem E data cap c)
    (opcode : readLE u.mem (E.sp + 180#64) 4 = codeOf verify)
    (site : CallSite E.sp fs q (evalEntry + 16585) u) (frame : q 5 = E.sp + 1840#64)
    (script : q 12 = E.script) (bit : (q 13).truncate 8 = if ok then (1 : BitVec 8) else 0)
    (low : (q 14).truncate 8 = 0#8)
    (next : Ending p H lib post S base start fs E mine k n verify ok (stackItems rows)) :
    Served p lib post u := by
  have room' := fixed.frame.room fixed.ses (by decide)
  have some : rows.length < outCap := by
    have := h.stack.fits
    simp at this
    omega
  -- the state after both calls
  have after (v : State) (ptr : Word) (pcAt : Word) (site : CallSite E.sp fs q pcAt v)
      (is : pcAt = if ok then evalEntry + 16682 else evalEntry + 16621)
      (copied : Copied v.mem E data cap c)
      (opcode : readLE v.mem (E.sp + 180#64) 4 = codeOf verify)
      (h : Stage H S base start E mine k v.mem n old room last out outCap
        (rows ++ [⟨ptr, answerSize ok, encodeBool ok⟩]) (scriptBlocks data cap)) :
      Served p lib post v := by
    subst is
    have linked := fixed.linked.work fixed.ses h.work
    have vecAt := h.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
    have errAt := h.cells (152#64, 8, E.err) (by simp [EvalCall.cells])
    obtain ⟨pc, r, f, m0, fs0⟩ := v
    obtain ⟨pcE, top, kept, rfl, df⟩ := site
    dsimp only at *
    subst pcE
    have kept' := calleeSaved_all.mp kept
    have bp := kept'.2.1.trans frame
    unfold Ending at next
    cases ok
    · obtain ⟨-, t, path, tls, same, state⟩ := afterFalse (f := f) (fs := fs0) linked room' bp errAt
        fixed.errSome (err_write fixed) opcode
      have df1 := path.direction.trans df
      have siteT (pcT : Word) (pc : t.pc = pcT) : EvalSite fs0 E pcT t :=
        ⟨pc, (same 4 (by simp)).trans top, (same 5 (by simp [calleeSaved])).trans bp,
          (same 12 (by simp [calleeSaved])).trans (kept'.2.2.1.trans script), tls, df1⟩
      refine .code path ?_
      cases verify
      · simp only [Bool.false_eq_true, ↓reduceIte] at state next
        rw [← stackItems_snoc (rows := rows) (row := ⟨ptr, answerSize false, encodeBool false⟩)]
          at next
        exact releasePhase fixed (state.2 ▸ h) (state.2 ▸ copied) (siteT _ state.1) next
      · simp only [Bool.false_eq_true, ↓reduceIte] at state next
        have keep : Changes [(E.err, 4)] m0 t.mem := state.2 ▸ storeLE_changes
        have stage := h.status fixed keep
        refine failPhase fixed stage (copied.same fun o i above => ?_) (siteT _ state.1) ?_ ?_ next
        · exact keep.read (Clear.apart (r := (E.sp + o, i)) (List.forall_mem_singleton.mpr
            (fixed.errApart.mono (E.slot o i above.1)).symm))
        · rw [same 14 (by simp [calleeSaved]), kept'.2.2.2.2.1]
          exact low
        · rw [state.2]
          exact StackReads.four _ _ _
    · obtain ⟨-, t, path, state⟩ := afterTrue (f := f) (fs := fs0) linked room' top bp vecAt opcode
      have df1 := path.direction.trans df
      refine .code path ?_
      cases verify
      · simp only [Bool.false_eq_true, ↓reduceIte] at state next
        obtain ⟨pc, tls, mem, regs⟩ := state
        rw [← stackItems_snoc (rows := rows) (row := ⟨ptr, answerSize true, encodeBool true⟩)]
          at next
        exact releasePhase fixed (mem ▸ h) (mem ▸ copied) ⟨pc, regs ▸ top, regs ▸ bp,
          regs ▸ kept'.2.2.1.trans script, tls, df1⟩ next
      · simp only [↓reduceIte] at state next
        obtain ⟨call, dst⟩ := state
        have link := link_changes call
        have stage := h.changes fixed link (by decide) (by decide)
        refine stage.popAbove fixed call df1 (by decide) dst fun w site same stage2 => ?_
        have linked2 := fixed.linked.work fixed.ses stage2.work
        have copied2 := (copied.same fun o i above =>
          link.read (above.clear (by decide))).same same
        have kept2 := calleeSaved_all.mp site.kept
        obtain ⟨pc, r2, f2, m2, fs2⟩ := w
        obtain ⟨rfl, top2, -, rfl, df2⟩ := site
        dsimp only at *
        obtain ⟨-, x, path2, pc, tls, mem, regs⟩ := afterPop (r := r2) (f := f2) (fs := fs2) linked2
        exact .code path2 (releasePhase fixed (mem ▸ stage2) (mem ▸ copied2) ⟨pc, regs ▸ top2,
          regs ▸ kept2.2.1.trans bp, regs ▸ kept2.2.2.1.trans (kept'.2.2.1.trans script), tls,
          path2.direction.trans df2⟩ next)
  have linked := fixed.linked.work fixed.ses h.work
  have vecAt := h.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
  obtain ⟨pc, r, f, m0, fs0⟩ := u
  obtain ⟨rfl, top, kept, rfl, df⟩ := site
  dsimp only at *
  have kept' := calleeSaved_all.mp kept
  obtain ⟨-, t, path, call, dst⟩ := dummyPop (f := f) (fs := fs0) linked room' top
    (kept'.2.1.trans frame) vecAt
  have link := link_changes call
  have stage := h.changes fixed link (by decide) (by decide)
  refine .code path (stage.popAbove fixed call (path.direction.trans df) (by decide) dst
    fun v site same stage2 => ?_)
  have linked2 := fixed.linked.work fixed.ses stage2.work
  have vecAt2 := stage2.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
  have copied2 := (copied.same fun o i above => link.read (above.clear (by decide))).same same
  have opcode2 := (same 180#64 4 (by decide)).trans
    ((link.read ((by decide : Above 180#64 4).clear (by decide))).trans opcode)
  obtain ⟨pc, r2, f2, m2, fs2⟩ := v
  obtain ⟨rfl, top2, kept2, rfl, df2⟩ := site
  dsimp only at *
  have kept3 (j : Nat) (mem : j ∈ calleeSaved) := (kept2 j mem).trans (kept j mem)
  have kept3' := calleeSaved_all.mp kept3
  obtain ⟨-, w, path2, call2, dst2, src2⟩ := answerPush (ok := ok) (f := f2) (fs := fs2) linked2
    room' top2 (kept3'.2.1.trans frame) vecAt2 (by rw [kept3'.2.2.2.1]; exact bit)
  have link2 := link_changes call2
  have stage3 := stage2.changes fixed link2 (by decide) (by decide)
  refine .code path2 (stage3.pushCall helpers answers fixed some call2 (path2.direction.trans df2)
    (by cases ok <;> decide) dst2 src2 fun x ptr site same2 stage4 => ?_)
  exact after x ptr _ ⟨site.pc, site.top, fun j mem => (site.kept j mem).trans (kept3 j mem),
    site.tls, site.direction⟩ rfl
    ((copied2.same fun o i above => link2.read (above.clear (by decide))).same same2)
    ((same2 180#64 4 (by decide)).trans
      ((link2.read ((by decide : Above 180#64 4).clear (by decide))).trans opcode2)) stage4

/-- The end of the opcode, from the removed operands to the next opcode. -/
theorem endPhase (helpers : StackHelpers p base) (answers : Answers p H S base)
    (fixed : EvalFixed p H lib S base start fs E)
    (flagsArg : E.flags = Eval.Consensus.argument flags)
    (h : Stage H S base start E mine (k + 1) u.mem n old room last out outCap (rows ++ [row])
      (scriptBlocks data cap))
    (copied : Copied u.mem E data cap c)
    (opcode : readLE u.mem (E.sp + 180#64) 4 = codeOf verify)
    (site : CallSite E.sp fs q (evalEntry + 16509) u) (frame : q 5 = E.sp + 1840#64)
    (script : q 12 = E.script) (bit : (q 13).truncate 8 = if ok then (1 : BitVec 8) else 0)
    (low : (q 14).truncate 8 = 0#8) (first : u.regs 0 = out)
    (end_ : u.regs 6 = out + word (24 * (rows.length + 1)))
    (next : if flags.nullDummy = true ∧ row.bytes ≠ [] then
        Failing p H lib post S base start fs E mine k 27
      else Ending p H lib post S base start fs E mine k n verify ok (stackItems rows)) :
    Served p lib post u := by
  have room' := fixed.frame.room fixed.ses (by decide)
  have linked := fixed.linked.work fixed.ses h.work
  have flagsAt := h.cells (104#64, 4, E.flags) (by simp [EvalCall.cells])
  have small := le_trans h.stack.fits h.stack.small
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  rw [List.length_append, List.length_singleton] at small
  dsimp only at flagsAt
  rw [flagsArg] at flagsAt
  obtain ⟨pc, r, f, m0, fs0⟩ := u
  obtain ⟨rfl, top, kept, rfl, df⟩ := site
  dsimp only at *
  have kept' := calleeSaved_all.mp kept
  obtain ⟨-, t, path, state⟩ := dummyEnter (f := f) (fs := fs0) linked room' top
    (kept'.2.1.trans frame) flagsAt first end_ (Nat.succ_pos _) (by omega)
  have df1 := path.direction.trans df
  refine .code path ?_
  by_cases rule : flags.nullDummy = true
  swap
  · rw [ite_eq_right rule] at state
    rw [ite_eq_right (by simp [rule])] at next
    obtain ⟨pc, tls, mem, same⟩ := state
    exact answerPhase helpers answers fixed (mem ▸ h) (mem ▸ copied) (mem ▸ opcode)
      ⟨pc, (same 4 (by simp)).trans top, fun j mem => (same j (List.mem_cons_of_mem _ mem)).trans
        (kept j mem), tls, df1⟩ frame script bit low next
  rw [ite_eq_left rule] at state
  obtain ⟨call, a7, a6, a2⟩ := state
  have link := link_changes call
  have stage := h.changes fixed link (by decide) (by decide)
  refine stage.rangeCall helpers fixed call df1 (by decide) a7
    (by rw [a6, List.length_append, List.length_singleton]) a2 (by simp)
    fun v site same stage2 => ?_
  have linked2 := fixed.linked.work fixed.ses stage2.work
  have vecAt := stage2.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
  have errAt := stage2.cells (152#64, 8, E.err) (by simp [EvalCall.cells])
  have copied2 := (copied.same fun o i above => link.read (above.clear (by decide))).same same
  have opcode2 := (same 180#64 4 (by decide)).trans
    ((link.read ((by decide : Above 180#64 4).clear (by decide))).trans opcode)
  obtain ⟨header, -, -, source, -, short⟩ := stage2.top fixed
  have kept2 := calleeSaved_all.mp site.kept
  simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at kept2
  obtain ⟨pc, r2, f2, m2, fs2⟩ := v
  obtain ⟨rfl, top2, -, rfl, df2⟩ := site
  dsimp only at *
  have kept3 (j : Nat) (mem : j ∈ calleeSaved) (ne : j ≠ 15) : r2 j = r j := by
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact kept2.1
    · exact kept2.2.1
    · exact kept2.2.2.1
    · exact kept2.2.2.2.1
    · exact kept2.2.2.2.2.1
    · exact absurd rfl ne
  obtain ⟨-, w, path2, pc, tls, mem, same3⟩ := dummyTest (f := f2) (fs := fs2) linked2 room'
    (kept2.2.1.trans (kept'.2.1.trans frame)) vecAt readVec stage2.stack.first kept2.2.2.2.2.2 rfl
    source header.first header.last (by omega)
  have df3 := path2.direction.trans df2
  -- R15 is free from here on
  have siteW : CallSite E.sp fs2 (put q 15 (w.regs 15)) w.pc w := by
    refine ⟨rfl, (same3 4 (by simp)).trans top2, fun j mem' => ?_, tls, df3⟩
    by_cases eq : j = 15
    · subst eq
      simp [put_apply]
    · simp only [put_apply, eq, ↓reduceIte]
      exact (same3 j (List.mem_cons_of_mem _ mem')).trans ((kept3 j mem' eq).trans (kept j mem'))
  refine .code path2 ?_
  by_cases empty : row.bytes = []
  · rw [ite_eq_left (by simp [empty])] at pc
    rw [ite_eq_right (by simp [empty])] at next
    rw [pc] at siteW
    exact answerPhase helpers answers fixed (mem ▸ stage2) (mem ▸ copied2) (mem ▸ opcode2) siteW
      (by simpa [put_apply] using frame) (by simpa [put_apply] using script)
      (by simpa [put_apply] using bit) (by simpa [put_apply] using low) next
  rw [ite_eq_right (by simpa using empty)] at pc
  rw [ite_eq_left ⟨rule, empty⟩] at next
  have keptW := calleeSaved_all.mp siteW.kept
  simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at keptW
  have topW := siteW.top
  obtain ⟨pcW, r3, f3, m3, fs3⟩ := w
  dsimp only at *
  subst pc mem tls
  obtain ⟨-, x, path3, tls, same4, pc, mem⟩ := dummyFail (f := f3) (fs := fs3) linked2 room'
    (keptW.2.1.trans frame) errAt fixed.errSome (err_write fixed)
  have keep : Changes [(E.err, 4)] m3 x.mem := mem ▸ storeLE_changes
  have stage3 := (stage2.status fixed keep).fewer (j := 1)
  refine .code path3 (failPhase fixed stage3 (copied2.same fun o i above => ?_) ⟨pc,
    (same4 4 (by simp)).trans topW, (same4 5 (by simp [calleeSaved])).trans (keptW.2.1.trans frame),
    (same4 12 (by simp [calleeSaved])).trans (keptW.2.2.1.trans script), tls,
    path3.direction.trans df3⟩ ?_ ?_ next)
  · exact keep.read (Clear.apart (r := (E.sp + o, i)) (List.forall_mem_singleton.mpr
      (fixed.errApart.mono (E.slot o i above.1)).symm))
  · rw [same4 14 (by simp [calleeSaved]), keptW.2.2.2.2.1]
    exact low
  · rw [mem]
    exact StackReads.four _ _ _

end BtcLean.Impl.ISA.X86.Interpreter.Multi
