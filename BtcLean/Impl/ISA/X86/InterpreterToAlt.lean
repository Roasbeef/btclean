import BtcLean.Impl.ISA.X86.InterpreterDropRun
import BtcLean.Impl.ISA.X86.InterpreterSize
import BtcLean.Impl.ISA.X86.InterpreterToAltCode
import BtcLean.Impl.ISA.X86.InterpreterToAltPlace

/-!
  # OP_TOALTSTACK on x86-64

  Checked claims:
  * `toAltRuns`: the opcode moves the top element of the main stack to the
    alternative stack, with at most two requests. An empty main stack gives
    the status 17.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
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

/-- After the copy the top element of the main stack is removed. -/
private theorem toAltEnd (fixed : EvalFixed p H lib S base start fs E) (exec : EvalExec S E)
    (h : Between H S base start E mine k u.mem s L) (rows : L.rows = front ++ [row])
    (site : EvalSite fs E (evalEntry + 4452) u)
    (done : Handled p H lib post S base start fs E mine k
      (.ok { s with stack := stackItems front })) : Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.stage.work
  have room := fixed.frame.room fixed.ses (by decide)
  have read : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  have vecAt : readLE u.mem (E.sp + 160#64) 8 = E.vec :=
    h.stage.cells (160#64, 8, E.vec) (by simp [EvalCall.cells, EvalCall.during])
  have stage : Stage H S base u.mem ((E.during s L).owning L.blocks) (L.altBlocks ++ mine) k u.mem
      s.opCount L.old L.room L.last L.out L.cap L.rows [] := h.stage.restart
  have fixed' : EvalFixed p H lib S base u.mem fs ((E.during s L).owning L.blocks) :=
    h.stage.fixed fixed.during
  rw [rows] at stage
  obtain ⟨-, last, few, -⟩ := stage.top fixed'
  have first := stage.stack.first
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, pcT, tlsT, regs, r1, r2, same⟩ := toAltRemove (f := f) (fs := fsV) linked
    room frame vecAt read first last rfl few
  subst same
  refine .code path (removeTop fixed' stage ⟨pcT, (regs 4 (by decide) (by decide)
    (by decide)).trans top, (regs 5 (by decide) (by decide) (by decide)).trans frame,
    (regs 12 (by decide) (by decide) (by decide)).trans script, tlsT, path.direction.trans df⟩
    r2 r1 fun v old room' last' out cap rows' siteV r13 r15 r2 items stageV => ?_)
  exact done v (L.main old room' last' out cap rows') ⟨siteV.1, siteV.2, siteV.3, siteV.4,
    siteV.5, siteV.6⟩ r13 r15 r2
    (Between.resume (k := k) (j := 0) (z := E.cursor) fixed exec h items stageV)

/-- OP_TOALTSTACK. -/
theorem toAltRuns : OpcodeRuns 2 0x6b := by
  intro p H lib S base start fs E table tx cache ctx c encode pair mine k data next s L u post
    around at_ _ done
  have live : s.conditions.all id = true := at_.reached.resolve_right (by decide)
  rw [handle, ite_eq_left live] at done
  change Handled p H lib post S base start fs E mine k (match s.stack with
    | [] => .error .invalidStackOperation
    | x :: rest => .ok { s with stack := rest, altStack := x :: s.altStack }) at done
  have fixed := around.fixed
  have h := at_.between.less (k := k + 2) (by omega)
  have linked := fixed.linked.work fixed.ses h.stage.work
  have room := fixed.frame.room fixed.ses (by decide)
  have read : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  have cell (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ (E.during s L).cells) :
      readLE u.mem (E.sp + o) i = w := h.stage.cells _ mem
  have vecAt := cell 160#64 8 E.vec (by simp [EvalCall.cells, EvalCall.during])
  have altEnd : readLE u.mem (E.sp + 328#64) 8 = nextPlace L.altOut L.altRows :=
    cell 328#64 8 _ (by simp [EvalCall.cells, EvalCall.during, nextPlace])
  have altStop := cell 336#64 8 (L.altOut + word (24 * L.altCap))
    (by simp [EvalCall.cells, EvalCall.during])
  have small : L.altRows.length ≤ 1000 := by
    have := at_.side
    rw [← h.altItems, stackItems_length] at this
    omega
  have site := at_.site
  rw [show target 0x6b = evalEntry + 4261 by decide] at site
  rcases List.eq_nil_or_concat' L.rows with none | ⟨front, row, rows⟩
  · have empty : s.stack = [] := by rw [← h.items, none]; rfl
    rw [empty] at done
    obtain ⟨pc, r, f, m, fsV⟩ := u
    obtain ⟨pcE, top, frame, script, tls, df⟩ := site
    dsimp only at *
    subst pcE tls
    obtain ⟨-, v, path, failed⟩ := toAltNothing (f := f) (fs := fsV) linked room top frame vecAt
      read h.stage.stack.first (h.stage.stack.last.trans (by rw [none]; simp))
      (cell 152#64 8 E.err (by simp [EvalCall.cells, EvalCall.during]))
      (cell 320#64 8 L.altOut (by simp [EvalCall.cells, EvalCall.during])) altEnd fixed.errSome
      (err_write fixed)
    exact .code path (Between.failed (j := 2) fixed at_.exec h done (script ▸ failed)
      (path.direction.trans df))
  have stack : s.stack = row.bytes :: stackItems front := by
    rw [← h.items, rows, stackItems_snoc]
  rw [stack] at done
  dsimp only at done
  have pushed : AltPushed p H lib post S base start fs E mine k s L row.bytes :=
    fun v out cap rows' siteV between => toAltEnd fixed at_.exec between rows siteV done
  have stage := h.stage
  rw [rows] at stage
  obtain ⟨-, last, few, -⟩ := stage.top fixed.during
  have first := stage.stack.first
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, pcT, tlsT, regs, r3, r13, same⟩ := toAltEnter (f := f) (fs := fsV) linked
    room frame vecAt read first last rfl few altEnd
  refine .code path ?_
  have siteT : EvalSite fsV E (evalEntry + 4311) t := ⟨pcT, (regs 4 (by decide)).trans top,
    (regs 5 (by decide)).trans frame, (regs 12 (by decide)).trans script, tlsT,
    path.direction.trans df⟩
  subst same
  by_cases full : L.altRows.length = L.altCap
  · have linkedT := linked
    obtain ⟨pcU, q, e, heap, fsU⟩ := t
    obtain ⟨pcQ, topT, frameT, scriptT, tlsQ, dfT⟩ := siteT
    dsimp only at *
    subst pcQ tlsQ
    obtain ⟨-, v, path2, call, dst, pos, src⟩ := toAltFull (f := e) (fs := fsU) linkedT room topT
      frameT r3 r13 (altStop.trans (by rw [nextPlace, full]))
    have one : units (24 * grown L.altRows.length) = 1 := units_one (by unfold grown; omega)
    have quiet := h.quiet fixed at_.exec (link_changes call) (by decide) (by decide)
    refine .code path2 (Between.altGrow (k := k) (mine := mine) fixed at_.exec
      (by rw [one]; exact quiet) rows call (path2.direction.trans dfT) (by decide) dst pos src
      full (by omega) fun w array a siteW between => ?_)
    have linkedW := fixed.linked.work fixed.ses between.stage.work
    have kept := calleeSaved_all.mp siteW.kept
    obtain ⟨pcW, x, e', heapW, fsW⟩ := w
    obtain ⟨pcQ, topW, -, tlsW, dfW⟩ := siteW
    dsimp only at *
    subst pcQ tlsW
    obtain ⟨-, z, path3, pcZ, tlsZ, regsZ, same⟩ := toAltGrown (f := e') (fs := fsW) (r := x)
      linkedW
    subst same
    exact .code path3 (pushed z array _ _ ⟨pcZ, regsZ ▸ topW, regsZ ▸ kept.2.1.trans frameT,
      regsZ ▸ kept.2.2.1.trans scriptT, tlsZ, path3.direction.trans dfW⟩ between)
  · exact altPlace fixed at_.exec (Between.fewer (k := k + 1) (j := 1) h)
      (lt_of_le_of_ne h.alt.fits full) rows siteT r3 r13 pushed

end BtcLean.Impl.ISA.X86.Interpreter
