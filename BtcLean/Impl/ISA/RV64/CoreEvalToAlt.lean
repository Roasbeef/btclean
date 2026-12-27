import BtcLean.Impl.ISA.RV64.CoreEvalDropRun
import BtcLean.Impl.ISA.RV64.CoreEvalSize
import BtcLean.Impl.ISA.RV64.CoreEvalToAltCode
import BtcLean.Impl.ISA.RV64.CoreEvalToAltPlace

/-!
  # OP_TOALTSTACK on RV64

  Checked claims:
  * `toAltRuns`: the opcode moves the top element of the main stack to the
    alternative stack, with at most two requests. An empty main stack gives
    the status 17.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Spend (handle)
open CoreSpend
open BtcLean.Script (ExecState)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {cell : Word} {E : EvalCall} {mine : List (Word × Nat)} {k : Nat}
  {front : List StackRow} {row : StackRow} {s : ExecState} {L : Layout} {u : State}
  {post : State → Prop}

/-- After the copy the top element of the main stack is removed. -/
private theorem toAltEnd (fixed : EvalFixed p H lib S base start cell E) (exec : EvalExec S E)
    (h : Between H S base start E mine k u.mem s L) (rows : L.rows = front ++ [row])
    (site : EvalSite (E.during s L) (evalEntry + 5102) u)
    (done : Handled p H lib post S base start E mine k
      (.ok { s with stack := stackItems front })) : Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.stage.work
  have read := span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  have write := span_part fixed.ses.write fixed.inside fixed.ses.gap
  have stage : Stage H S base u.mem ((E.during s L).owning L.blocks) (L.altBlocks ++ mine) k u.mem
      s.opCount L.old L.room L.last L.out L.cap L.rows [] := h.stage.restart
  have fixed' : EvalFixed p H lib S base u.mem cell ((E.during s L).owning L.blocks) :=
    h.stage.fixed fixed.during
  rw [rows] at stage
  obtain ⟨header, last, few, source, -, -⟩ := stage.top fixed'
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  have hold' : EvalHold ((E.during s L).owning L.blocks) r := hold
  refine stage.dropTop fixed' hold' (toAltRemove linked hold.all.2.2.2.1 read write
    fixed.vecEven stage.stack.first last rfl few source (place_even h.stage.even front)
    (stage.topVec fixed') header.first header.stop) ?_
  intro v old room' last' out cap rows' siteV r25 r26 r20 r12 items stageV
  have holdV : EvalHold (E.during { s with stack := stackItems front }
    (L.main old room' last' out cap rows')) v.regs := siteV.hold
  exact done v (L.main old room' last' out cap rows') ⟨siteV.pc, holdV⟩ r25 r26 r20 r12
    (h.resume (k := k) (j := 0) (z := E.cursor) fixed exec items stageV)

/-- OP_TOALTSTACK. -/
theorem toAltRuns : OpcodeRuns 2 0x6b := by
  intro p H lib S base start cell E table tx cache ctx c encode pair mine k data next s L u post
    around at_ _ done
  have live : s.conditions.all id = true := at_.reached.resolve_right (by decide)
  rw [handle, ite_eq_left live] at done
  change Handled p H lib post S base start E mine k (match s.stack with
    | [] => .error .invalidStackOperation
    | x :: rest => .ok { s with stack := rest, altStack := x :: s.altStack }) at done
  have fixed := around.fixed
  have h := at_.between.less (k := k + 2) (by omega)
  have linked := fixed.linked.work fixed.ses h.stage.work
  have room := fixed.frame.room fixed.ses
  have read := span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  have cell (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ (E.during s L).cells) :
      readLE u.mem (E.sp + o) i = w := h.stage.cells _ mem
  have altStart := cell 336#64 8 L.altOut (by simp [EvalCall.cells, EvalCall.during])
  have altEnd : readLE u.mem (E.sp + 344#64) 8 = nextPlace L.altOut L.altRows :=
    cell 344#64 8 _ (by simp [EvalCall.cells, EvalCall.during, nextPlace])
  have altStop := cell 352#64 8 (L.altOut + word (24 * L.altCap))
    (by simp [EvalCall.cells, EvalCall.during])
  have small : L.altRows.length ≤ 1000 := by
    have := at_.side
    rw [← h.altItems, stackItems_length] at this
    omega
  have writeErr : DataAccess p.writable E.err 4 := err_write fixed
  have site := at_.site
  rw [show target 0x6b = evalEntry + 4960 by decide] at site
  rcases List.eq_nil_or_concat' L.rows with none | ⟨front, row, rows⟩
  · have empty : s.stack = [] := by rw [← h.items, none]; rfl
    rw [empty] at done
    obtain ⟨pc, r, m⟩ := u
    obtain ⟨pcE, hold⟩ := site
    dsimp only at *
    subst pcE
    obtain ⟨v, path, failed⟩ := toAltNothing linked room hold.all.1 hold.all.2.2.2.1 read
      fixed.vecEven h.stage.stack.first (h.stage.stack.last.trans (by rw [none]; simp))
      hold.all.2.2.2.2.2.1 altStart altEnd fixed.errSome writeErr
    exact .code path (Between.failed (j := 2) fixed at_.exec h done hold failed)
  have stack : s.stack = row.bytes :: stackItems front := by
    rw [← h.items, rows, stackItems_snoc]
  rw [stack] at done
  dsimp only at done
  have pushed : AltPushed p H lib post S base start E mine k s L row.bytes :=
    fun v out cap rows' siteV between =>
      toAltEnd fixed at_.exec between rows ⟨siteV.pc, siteV.hold⟩ done
  have stage := h.stage
  rw [rows] at stage
  obtain ⟨-, last, few, -⟩ := stage.top fixed.during
  have first := stage.stack.first
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  obtain ⟨⟨pcT, g, mT⟩, path, pcT', kept, r8, r20, r14, same⟩ := toAltEnter linked room hold.all.1
    hold.all.2.2.2.1 read fixed.vecEven first last rfl few altEnd altStop
  dsimp only at pcT' kept r8 r20 r14 same
  subst same pcT'
  have holdT := hold.keep kept
  refine .code path ?_
  by_cases full : L.altRows.length = L.altCap
  · obtain ⟨v, path2, pcV, link, keptV, dst, pos, src, same⟩ := toAltFull linked holdT.all.1 r8 r20
      (r14.trans (by rw [nextPlace, full]))
    have holdV := holdT.keep keptV
    have one : units (24 * grown L.altRows.length) = 1 := units_one (by unfold grown; omega)
    refine .code path2 (Between.altGrow (u := v) (g := v.regs) (m := v.mem) (mine := mine) (k := k)
      fixed at_.exec (by rw [one]; exact same.symm ▸ h) rows
      ⟨pcV, rfl, link, holdV.all.1, fun _ _ => rfl⟩ (by decide) dst pos src full
      (small.trans (by decide)) fun w array a siteW between => ?_)
    have linkedW := fixed.linked.work fixed.ses between.stage.work
    have holdW := holdV.back siteW
    obtain ⟨pcW, x, mW⟩ := w
    obtain ⟨pcE, -, -⟩ := siteW
    dsimp only at *
    subst pcE
    obtain ⟨z, path3, rfl⟩ := toAltGrown (r := x) linkedW
    exact .code path3 (pushed _ array _ _ ⟨rfl, holdW⟩ between)
  · exact altPlace fixed at_.exec (h.fewer (k := k + 1) (j := 1))
      (lt_of_le_of_ne h.alt.fits full) rows
      ⟨rfl, holdT⟩ r8 r20 r14 pushed

end BtcLean.Impl.ISA.RV64.CoreEval
