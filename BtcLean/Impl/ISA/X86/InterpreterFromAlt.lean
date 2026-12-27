import BtcLean.Impl.ISA.X86.InterpreterAltPop
import BtcLean.Impl.ISA.X86.InterpreterFromAltPush
import BtcLean.Impl.ISA.X86.InterpreterLoopCode
import BtcLean.Impl.ISA.X86.InterpreterSize

/-!
  # OP_FROMALTSTACK on x86-64

  Checked claims:
  * `fromAltRuns`: the opcode moves the top element of the alternative stack
    to the main stack, with at most two requests. An empty alternative stack
    gives the status 18.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (handle)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (ExecState)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs : Word} {E : EvalCall} {mine : List (Word × Nat)} {k : Nat}
  {front : List StackRow} {row : StackRow} {s : ExecState} {L : Layout} {u : State}
  {post : State → Prop}

/-- The elements of the main stack are counted, and the opcode ends. -/
private theorem fromAltEnd (fixed : EvalFixed p H lib S base start fs E)
    (h : Between H S base start E mine k u.mem s L) (site : EvalSite fs E (evalEntry + 652) u)
    (r13 : u.regs 13 = nextPlace L.altOut L.altRows) (r15 : u.regs 15 = L.altOut)
    (done : Handled p H lib post S base start fs E mine k (.ok s)) : Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.stage.work
  have room := fixed.frame.room fixed.ses (by decide)
  have read : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  have vecAt : readLE u.mem (E.sp + 160#64) 8 = E.vec :=
    h.stage.cells (160#64, 8, E.vec) (by simp [EvalCall.cells, EvalCall.during])
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, pcT, tlsT, topT, frameT, scriptT, s13, s15, r2, same⟩ := sizeCount
    (f := f) (fs := fsV) linked room top frame vecAt read h.stage.stack.first h.stage.stack.last
    (le_trans h.stage.stack.fits h.stage.stack.small)
  exact .code path (done t L ⟨pcT, topT, frameT, scriptT.trans script, tlsT,
    path.direction.trans df⟩ (s13.trans r13) (s15.trans r15) r2 (same.symm ▸ h))

/-- The element is removed from the alternative stack. -/
private theorem fromAltDrop (fixed : EvalFixed p H lib S base start fs E) (exec : EvalExec S E)
    (h : Between H S base start E mine k u.mem s L) (rows : L.altRows = front ++ [row])
    (site : EvalSite fs E (evalEntry + 4691) u)
    (r1 : u.regs 1 = L.altOut + word (24 * L.altRows.length)) (r15 : u.regs 15 = L.altOut)
    (done : Handled p H lib post S base start fs E mine k
      (.ok { s with altStack := stackItems front })) : Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.stage.work
  have room := fixed.frame.room fixed.ses (by decide)
  have i := h.sideItem fixed rows
  have fixed' : EvalFixed p H lib S base u.mem fs ((E.during s L).owning L.blocks) :=
    h.stage.fixed fixed.during
  obtain ⟨header, -⟩ := i.spans (mine := mine) fixed' h.stage.restart
  have far := (i.outer (mine := mine) h.stage.restart).1
  have small := h.alt.small
  have fits := h.alt.fits
  rw [rows, List.length_append, List.length_singleton] at fits r1
  obtain ⟨popped, news, trail, listed⟩ := h.altPopped fixed exec rows
  have source := i.source
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, rest⟩ := fromAltPop (f := f) (fs := fsV) (count := front.length)
    (head := nextPlace L.altOut front) linked room top frame (r1.trans (by
      rw [nextPlace, BitVec.add_assoc]
      exact congrArg (L.altOut + ·) (Counts.add (24 * front.length) 24).symm)) r15 rfl
    (by omega) header (far.mono fixed.frame.inside) source.first source.stop
  have dfT := path.direction.trans df
  refine .code path ?_
  by_cases null : row.ptr = 0
  · rw [ite_eq_left null] at rest
    obtain ⟨pcT, tlsT, regs, r13, same⟩ := rest
    have empty : row.blocks = [] := by
      rw [StackRow.blocks, source.null.mpr null, scriptBlocks_none]
    rw [empty, List.nil_append, ← same] at popped
    exact fromAltEnd fixed popped ⟨pcT, (regs 4 (by decide) (by decide)).trans top,
      (regs 5 (by decide) (by decide)).trans frame, (regs 12 (by decide) (by decide)).trans script,
      tlsT, dfT⟩ r13 ((regs 15 (by decide) (by decide)).trans r15) done
  rw [ite_eq_right null] at rest
  obtain ⟨call, block, count⟩ := rest
  have some : row.blocks = [(row.ptr, row.cap)] := blocks_some fun eq => null (source.null.mp eq)
  rw [some] at listed popped
  refine popped.release fixed exec trail (fun b mem => listed b (List.mem_append_right _ mem))
    (listed _ (by simp)) call dfT (by decide) block count
    (lt_of_le_of_lt source.small (by decide)) fun v siteV between => ?_
  have linkedV := fixed.linked.work fixed.ses between.stage.work
  have keptV := calleeSaved_all.mp siteV.kept
  simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at keptV
  have alt := between.stage.cells (320#64, 8, L.altOut)
    (by simp [EvalCall.cells, EvalCall.during])
  have altEnd := between.stage.cells (328#64, 8, nextPlace L.altOut front)
    (by simp [EvalCall.cells, EvalCall.during, nextPlace])
  obtain ⟨pcV, x, e, mV, fsW⟩ := v
  obtain ⟨pcE, topV, -, tlsV, dfV⟩ := siteV
  dsimp only at *
  subst pcE tlsV
  obtain ⟨-, z, pathZ, pcZ, tlsZ, regs, same⟩ := fromAltFreed (f := e) (fs := fsW) (r := x)
    linkedV room (keptV.2.1.trans frame) alt altEnd
  refine .code pathZ (fromAltEnd fixed (same.symm ▸ between) ⟨pcZ, ?_, ?_, ?_, tlsZ,
    pathZ.direction.trans dfV⟩ ?_ ?_ done) <;> rw [regs]
  · exact topV
  · exact keptV.2.1.trans frame
  · exact keptV.2.2.1.trans script
  · rfl
  · rfl

/-- OP_FROMALTSTACK. -/
theorem fromAltRuns : OpcodeRuns 2 0x6c := by
  intro p H lib S base start fs E table tx cache ctx c encode pair mine k data next s L u post
    around at_ _ done
  have live : s.conditions.all id = true := at_.reached.resolve_right (by decide)
  rw [handle, ite_eq_left live] at done
  change Handled p H lib post S base start fs E mine k (match s.altStack with
    | [] => .error .invalidAltstackOperation
    | x :: rest => .ok { s with stack := x :: s.stack, altStack := rest }) at done
  have fixed := around.fixed
  have h := at_.between.less (k := k + 1 + growth L.rows.length L.cap)
    (by have := growth_wide L.rows.length L.cap; omega)
  have linked := fixed.linked.work fixed.ses h.stage.work
  have room := fixed.frame.room fixed.ses (by decide)
  have read : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  have cell (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ (E.during s L).cells) :
      readLE u.mem (E.sp + o) i = w := h.stage.cells _ mem
  have vecAt := cell 160#64 8 E.vec (by simp [EvalCall.cells, EvalCall.during])
  have alt := cell 320#64 8 L.altOut (by simp [EvalCall.cells, EvalCall.during])
  have altEnd := cell 328#64 8 (L.altOut + word (24 * L.altRows.length))
    (by simp [EvalCall.cells, EvalCall.during])
  have few := at_.few
  rw [← h.altItems, ← h.items, stackItems_length, stackItems_length] at few
  have site := at_.site
  rw [show target 0x6c = evalEntry + 4480 by decide] at site
  rcases List.eq_nil_or_concat' L.altRows with none | ⟨front, row, rows⟩
  · have empty : s.altStack = [] := by rw [← h.altItems, none]; rfl
    rw [empty] at done
    obtain ⟨pc, r, f, m, fsV⟩ := u
    obtain ⟨pcE, top, frame, script, tls, df⟩ := site
    dsimp only at *
    subst pcE tls
    obtain ⟨-, v, path, pcV, tlsV, topV, frameV, scriptV, r15, r14, same⟩ := fromAltNothing
      (f := f) (fs := fsV) linked room top frame
      (cell 152#64 8 E.err (by simp [EvalCall.cells, EvalCall.during])) alt
      (altEnd.trans (by simp [none])) fixed.errSome (err_write fixed)
    refine .code path (done v s L (.inr ⟨⟨pcV, topV, frameV, scriptV.trans script, tlsV,
      path.direction.trans df⟩, none⟩) r15 (by rw [r14]; rfl) ?_
      (same.symm ▸ (h.less (k := k) (by omega)).status fixed at_.exec storeLE_changes))
    rw [same, StackReads.four]
    decide
  have stack : s.altStack = row.bytes :: stackItems front := by
    rw [← h.altItems, rows, stackItems_snoc]
  rw [stack] at done
  dsimp only at done
  have i := h.sideItem fixed rows
  have fixed' : EvalFixed p H lib S base u.mem fs ((E.during s L).owning L.blocks) :=
    h.stage.fixed fixed.during
  rw [rows, List.length_append, List.length_singleton] at few
  have short := h.altShort row (by simp [rows])
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, pcT, tlsT, regs, r0, r1, r3, r13, r15, same⟩ := fromAltEnter
    (head := nextPlace L.altOut front) (count := front.length) (f := f) (fs := fsV) linked room
    frame alt (altEnd.trans (by
      rw [rows, nextPlace, BitVec.add_assoc, List.length_append, List.length_singleton]
      exact congrArg (L.altOut + ·) (Counts.add (24 * front.length) 24).symm)) rfl (by omega)
    vecAt read h.stage.stack.last
  subst same
  refine .code path (fromAltPush (mine := mine) fixed' i h.stage.restart (by omega) ⟨⟨pcT, (regs 4
    (by decide)).trans top, (regs 5 (by decide)).trans frame, (regs 12 (by decide)).trans script,
    tlsT, path.direction.trans df⟩, r1.trans ?_, r15, r3⟩ r0 r13 short
    fun v old room' last out cap rows' siteV v1 v15 items stageV => ?_)
  · change _ = L.altOut + word (24 * L.altRows.length)
    rw [rows, nextPlace, BitVec.add_assoc, List.length_append, List.length_singleton]
    exact congrArg (L.altOut + ·) (Counts.add (24 * front.length) 24)
  · have between := Between.resume (j := 0) (z := E.cursor) fixed at_.exec
      (h.less (k := k) (by omega)) (items.trans (by rw [h.items])) stageV
    exact fromAltDrop fixed at_.exec between rows ⟨siteV.1, siteV.2, siteV.3, siteV.4, siteV.5,
      siteV.6⟩ v1 v15 done

end BtcLean.Impl.ISA.X86.Interpreter
