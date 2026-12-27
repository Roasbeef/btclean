import BtcLean.Impl.ISA.RV64.CoreEvalAltPop
import BtcLean.Impl.ISA.RV64.CoreEvalFromAltPush
import BtcLean.Impl.ISA.RV64.CoreEvalSeparatorCode
import BtcLean.Impl.ISA.RV64.CoreEvalSize

/-!
  # OP_FROMALTSTACK on RV64

  Checked claims:
  * `fromAltRuns`: the opcode moves the top element of the alternative stack
    to the main stack, with at most two requests. An empty alternative stack
    gives the status 18.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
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

/-- The elements of the main stack are counted, and the opcode ends. -/
private theorem fromAltEnd (fixed : EvalFixed p H lib S base start cell E)
    (h : Between H S base start E mine k u.mem s L)
    (site : EvalSite (E.during s L) (evalEntry + 806) u)
    (r25 : u.regs 25 = nextPlace L.altOut L.altRows) (r26 : u.regs 26 = L.altOut)
    (done : Handled p H lib post S base start E mine k (.ok s)) : Served p lib post u := by
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  obtain ⟨t, path, pcT, kept, t25, t26, t12, t20, same⟩ := separatorSkipped
    (fixed.linked.work fixed.ses h.stage.work) hold.all.2.2.2.1
    (span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩) fixed.vecEven
    h.stage.stack.first h.stage.stack.last (le_trans h.stage.stack.fits h.stage.stack.small)
    (fixed.third.now h.stage.work) fixed.third.read
  exact .code path (done t L ⟨pcT, hold.keep kept⟩ (t25.trans r25) (t26.trans r26) t20 t12
    (same.symm ▸ h))

/-- The element is removed from the alternative stack. -/
private theorem fromAltDrop (fixed : EvalFixed p H lib S base start cell E) (exec : EvalExec S E)
    (h : Between H S base start E mine k u.mem s L) (rows : L.altRows = front ++ [row])
    (site : EvalSite (E.during s L) (evalEntry + 3294) u)
    (r13 : u.regs 13 = L.altOut + word (24 * L.altRows.length)) (r26 : u.regs 26 = L.altOut)
    (done : Handled p H lib post S base start E mine k
      (.ok { s with altStack := stackItems front })) : Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.stage.work
  have room := fixed.frame.room fixed.ses
  have i := h.sideItem fixed rows
  have fixed' : EvalFixed p H lib S base u.mem cell ((E.during s L).owning L.blocks) :=
    h.stage.fixed fixed.during
  obtain ⟨header, -⟩ := i.spans (mine := mine) fixed' h.stage.restart
  have far := (i.outer (mine := mine) h.stage.restart).1
  have small := h.alt.small
  have fits := h.alt.fits
  rw [rows, List.length_append, List.length_singleton] at fits r13
  obtain ⟨popped, news, trail, listed⟩ := h.altPopped fixed exec rows
  have source := i.source
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  obtain ⟨t, path, same, kept, rest⟩ := fromAltPop (count := front.length)
    (head := nextPlace L.altOut front) linked room hold.all.1 (r13.trans (by
      rw [nextPlace, BitVec.add_assoc]
      exact congrArg (L.altOut + ·) (X86.Counts.add (24 * front.length) 24).symm)) r26 rfl
    (by omega) header i.even (far.mono fixed.frame.inside) source.first source.stop
  have holdT := hold.keep kept
  refine .code path ?_
  by_cases null : row.ptr = 0
  · rw [ite_eq_left null] at rest
    obtain ⟨pcT, t25, t26⟩ := rest
    have empty : row.blocks = [] := by
      rw [StackRow.blocks, source.null.mpr null, scriptBlocks_none]
    rw [empty, List.nil_append, ← same] at popped
    exact fromAltEnd fixed popped ⟨pcT, holdT⟩ t25 t26 done
  rw [ite_eq_right null] at rest
  obtain ⟨pcT, link, block, count⟩ := rest
  have some : row.blocks = [(row.ptr, row.cap)] := blocks_some fun eq => null (source.null.mp eq)
  rw [some] at listed popped
  rw [← same] at popped trail
  refine popped.release fixed exec trail (fun b mem => listed b (List.mem_append_right _ mem))
    (listed _ (by simp)) ⟨pcT, rfl, link, holdT.all.1, fun _ _ => rfl⟩ (by decide) block count
    (lt_of_le_of_lt source.small (by decide)) fun v siteV between => ?_
  have linkedV := fixed.linked.work fixed.ses between.stage.work
  have holdV := holdT.back siteV
  have alt := between.stage.cells (336#64, 8, L.altOut)
    (by simp [EvalCall.cells, EvalCall.during])
  have altEnd := between.stage.cells (344#64, 8, nextPlace L.altOut front)
    (by simp [EvalCall.cells, EvalCall.during, nextPlace])
  obtain ⟨pcV, x, mV⟩ := v
  obtain ⟨pcE, -, -⟩ := siteV
  dsimp only at *
  subst pcE
  obtain ⟨z, pathZ, pcZ, keptZ, z25, z26, same⟩ := fromAltFreed (r := x) linkedV room holdV.all.1
    alt altEnd
  exact .code pathZ (fromAltEnd (s := { s with altStack := stackItems front })
    (L := { L with altRows := front }) fixed (same.symm ▸ between) ⟨pcZ, holdV.keep keptZ⟩ z25
    z26 done)

/-- OP_FROMALTSTACK. -/
theorem fromAltRuns : OpcodeRuns 2 0x6c := by
  intro p H lib S base start cell E table tx cache ctx c encode pair mine k data next s L u post
    around at_ _ done
  have live : s.conditions.all id = true := at_.reached.resolve_right (by decide)
  rw [handle, ite_eq_left live] at done
  change Handled p H lib post S base start E mine k (match s.altStack with
    | [] => .error .invalidAltstackOperation
    | x :: rest => .ok { s with stack := x :: s.stack, altStack := rest }) at done
  have fixed := around.fixed
  have h := at_.between.less (k := k + 1 + growth L.rows.length L.cap)
    (by have := growth_wide L.rows.length L.cap; omega)
  have linked := fixed.linked.work fixed.ses h.stage.work
  have room := fixed.frame.room fixed.ses
  have read := span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  have writeErr : DataAccess p.writable E.err 4 := err_write fixed
  have cell (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ (E.during s L).cells) :
      readLE u.mem (E.sp + o) i = w := h.stage.cells _ mem
  have alt := cell 336#64 8 L.altOut (by simp [EvalCall.cells, EvalCall.during])
  have altEnd := cell 344#64 8 (L.altOut + word (24 * L.altRows.length))
    (by simp [EvalCall.cells, EvalCall.during])
  have few := at_.few
  rw [← h.altItems, ← h.items, stackItems_length, stackItems_length] at few
  have site := at_.site
  rw [show target 0x6c = evalEntry + 3140 by decide] at site
  rcases List.eq_nil_or_concat' L.altRows with none | ⟨front, row, rows⟩
  · have empty : s.altStack = [] := by rw [← h.altItems, none]; rfl
    rw [empty] at done
    obtain ⟨pc, r, m⟩ := u
    obtain ⟨pcE, hold⟩ := site
    dsimp only at *
    subst pcE
    have ended : L.altOut + word (24 * L.altRows.length) = L.altOut := by simp [none]
    obtain ⟨v, path, pcV, kept, r25, r26, r8, same⟩ := fromAltNothing linked room hold.all.1
      hold.all.2.2.2.2.2.1 alt (altEnd.trans ended) fixed.errSome writeErr
    refine .code path (done v r s L hold ⟨.inr ⟨pcV, none⟩, kept, r25.trans ended.symm, r26, r8⟩ ?_
      (same.symm ▸ (h.less (k := k) (by omega)).status fixed at_.exec storeLE_changes))
    rw [same]
    change readLE (storeLE 4 m E.err 18) E.err 4 = _
    rw [X86.StackReads.four]
    decide
  have stack : s.altStack = row.bytes :: stackItems front := by
    rw [← h.altItems, rows, stackItems_snoc]
  rw [stack] at done
  dsimp only at done
  have i := h.sideItem fixed rows
  have fixed' : EvalFixed p H lib S base u.mem _ ((E.during s L).owning L.blocks) :=
    h.stage.fixed fixed.during
  rw [rows, List.length_append, List.length_singleton] at few
  have short := h.altShort row (by simp [rows])
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  have headEnd : L.altOut + word (24 * L.altRows.length) = nextPlace L.altOut front + 24#64 := by
    rw [rows, nextPlace, BitVec.add_assoc, List.length_append, List.length_singleton]
    exact congrArg (L.altOut + ·) (X86.Counts.add (24 * front.length) 24).symm
  obtain ⟨⟨pcT, g, mT⟩, path, pcT', kept, t13, t26, t8, t20, t14, same⟩ := fromAltEnter
    (head := nextPlace L.altOut front) (count := front.length) linked room hold.all.1
    hold.all.2.2.2.1 read fixed.vecEven h.stage.stack.last h.stage.stack.stop alt
    (altEnd.trans headEnd) rfl (by omega)
  dsimp only at pcT' kept t13 t26 t8 t20 t14 same
  subst same pcT'
  have holdT := hold.keep kept
  refine .code path (fromAltPush (mine := mine) fixed' i h.stage.restart (by omega)
    ⟨⟨rfl, holdT⟩, t13.trans headEnd.symm, t26, t20⟩ t8 t14 short
    fun v old room' last out cap rows' siteV v13 v26 items stageV => ?_)
  have between := Between.resume (j := 0) (z := E.cursor) fixed at_.exec
    (h.less (k := k) (by omega)) (items.trans (by rw [h.items])) stageV
  exact fromAltDrop fixed at_.exec between rows ⟨siteV.pc, siteV.hold⟩ v13 v26 done

end BtcLean.Impl.ISA.RV64.CoreEval
