import BtcLean.Impl.ISA.RV64.CoreEvalBranch
import BtcLean.Impl.ISA.RV64.CoreEvalIfCode
import BtcLean.Impl.ISA.RV64.CoreEvalIfTest
import BtcLean.Impl.ISA.RV64.CoreEvalPopCall
import BtcLean.Impl.ISA.RV64.CoreEvalSize
import BtcLean.Impl.ISA.RV64.CoreEvalStackOpcode

/-!
  # OP_IF and OP_NOTIF on RV64

  In a branch that runs the opcodes remove the top element, and its value
  decides if the new branch runs. In a skipped branch they open another
  skipped branch and leave the stack alone.

  Checked claims:
  * `ifRuns`: both opcodes have the result of the reference, also in a
    skipped branch and with an empty stack.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Spend (handle)
open BtcLean.Script (ConditionStack Context ExecState Opcode castToBool)
open CoreSpend
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {cell : Word} {E : EvalCall} {mine : List (Word × Nat)} {k : Nat}
  {s : ExecState} {L : Layout} {u : State} {post : State → Prop} {bit : Bool} {op : UInt8}

/-- The new conditional is counted and the loop goes on. X24 already has the
new position of the first false conditional. -/
private theorem openBranch (fixed : EvalFixed p H lib S base start cell E) (exec : EvalExec S E)
    (h : Between H S base start E mine k u.mem s L) (few : s.conditions.length < 4000000)
    (pc : u.pc = evalEntry + 2320)
    (hold : EvalHold (E.during { s with conditions := bit :: s.conditions } L) u.regs)
    (first : u.regs 13 = L.out) (ended : u.regs 26 = L.out + word (24 * L.rows.length))
    (done : Handled p H lib post S base start E mine k
      (.ok { s with conditions := bit :: s.conditions })) : Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.stage.work
  have cell (o : Word) (w : Word) (mem : (o, 8, w) ∈ (E.during s L).cells) :
      readLE u.mem (E.sp + o) 8 = w := h.stage.cells _ mem
  have depth := cell 96#64 (E.during s L).depth (by simp [EvalCall.cells])
  change readLE u.mem _ 8 = word s.conditions.length at depth
  obtain ⟨pcU, r, m⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨t, path, pcT, kept, r25, r26, r20, r12, same⟩ := ifCounted linked
    (fixed.frame.room fixed.ses) hold.all.1 first ended
    (le_trans h.stage.stack.fits h.stage.stack.small)
    (cell 336#64 L.altOut (by simp [EvalCall.cells, EvalCall.during]))
    (cell 344#64 (L.altOut + word (24 * L.altRows.length))
      (by simp [EvalCall.cells, EvalCall.during]))
    (fixed.third.now h.stage.work) fixed.third.read depth few
  refine .code path (done t L ⟨pcT, hold.keep kept⟩ r25 r26 r20 r12 (h.branch fixed exec ?_ ?_))
  · rw [same]
    exact storeLE_changes.mono (by simp [spots])
  · rw [same, X86.StackReads.eight]
    rfl

/-- The rule for minimal operands is not a consensus rule. -/
private theorem minimalPolicy (flags : Script.Flags) :
    X86.Eval.Consensus.argument flags >>> 13 &&& 1#64 = 0#64 := by
  cases flags
  decide +revert +kernel

/-- The result of the reference. -/
private theorem if_eq {c : Context} {data : List UInt8} {next : Nat}
    (is : op = 0x63 ∨ op = 0x64) :
    handle c op data next s = if s.conditions.all id then match s.stack with
        | [] => .error .unbalancedConditional
        | top :: rest =>
          if c.sigVersion = .tapscript ∧ top ≠ [] ∧ top ≠ [1] then .error .tapscriptMinimalIf
          else .ok { s with
            stack := rest, conditions := branchValue op (castToBool top) :: s.conditions }
      else .ok { s with conditions := false :: s.conditions } := by
  rw [handle]
  cases s.conditions.all id with
  | false => rcases is with rfl | rfl <;> rfl
  | true =>
    simp only [↓reduceIte]
    obtain ⟨negated, place, value⟩ : ∃ negated, Opcode.ofByte op = .opIf negated ∧
        ∀ bit, (if negated then !bit else bit) = branchValue op bit := by
      rcases is with rfl | rfl
      · exact ⟨false, by decide, fun _ => rfl⟩
      · exact ⟨true, by decide, fun _ => rfl⟩
    rw [place, Script.Interpreter.execute, Script.Interpreter.conditional]
    cases s.stack with
    | nil => rfl
    | cons top rest => simp only [value, ↓reduceIte]

/-- OP_IF and OP_NOTIF. -/
theorem ifRuns (is : op = 0x63 ∨ op = 0x64) : OpcodeRuns 0 op := by
  intro p H lib S base start cell E table tx cache ctx c encode pair mine k data next s L u post
    around at_ _ done
  rw [if_eq is] at done
  have fixed := around.fixed
  have h := at_.between.fewer
  have linked := fixed.linked.work fixed.ses h.stage.work
  have room := fixed.frame.room fixed.ses
  have read := span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  have cell (o : Word) (w : Word) (mem : (o, 8, w) ∈ (E.during s L).cells) :
      readLE u.mem (E.sp + o) 8 = w := h.stage.cells _ mem
  have open_ : s.conditions.length < 4000000 := by
    have := at_.open_; have := at_.position; have := at_.inside; have := fixed.fits
    omega
  have site := at_.site
  rw [show target op = evalEntry + 2304 by rcases is with rfl | rfl <;> decide] at site
  have code := at_.code
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  have regs := hold.all
  have closed : r 24 = closedWord (.ofList s.conditions) := regs.2.2.2.2.2.2.2.2.2.1
  obtain ⟨⟨pcU, q, mT⟩, path, pcT, kept, r26, r13, same⟩ := ifEnter linked regs.2.2.2.1 read
    fixed.vecEven h.stage.stack.first h.stage.stack.last closed
  dsimp only at pcT kept r26 r13 same
  subst same
  refine .code path ?_
  have holdT := hold.keep fun j mem => kept j (List.mem_cons_of_mem _ mem)
  rw [closedWord_test (by omega)] at pcT
  cases run : s.conditions.all id with
  | false =>
    rw [run] at done pcT
    refine openBranch (u := ⟨pcU, q, mT⟩) fixed at_.exec h open_ pcT
      (holdT.branch (fun _ _ _ => rfl) ?_) r13 r26 done
    rw [closedWord_cons, run]
    exact (kept 24 (by decide)).trans closed
  | true =>
    rw [run] at done pcT
    simp only [↓reduceIte] at done pcT
    subst pcT
    rcases List.eq_nil_or_concat' L.rows with none | ⟨front, row, some⟩
    · have empty : s.stack = [] := by rw [← h.items, none]; rfl
      rw [empty] at done
      have writeErr : DataAccess p.writable E.err 4 := err_write fixed
      obtain ⟨v, more, failed⟩ := ifNothing linked room holdT.all.1
        (by rw [r26, r13, none]; simp) holdT.all.2.2.2.2.2.1
        (cell 336#64 L.altOut (by simp [EvalCall.cells, EvalCall.during]))
        (cell 344#64 (L.altOut + word (24 * L.altRows.length))
          (by simp [EvalCall.cells, EvalCall.during])) fixed.errSome writeErr
      exact .code more (Between.failed (j := 0) fixed at_.exec h done holdT failed)
    have stage : Stage H S base mT ((E.during s L).owning L.blocks) (L.altBlocks ++ mine) k mT
        s.opCount L.old L.room L.last L.out L.cap L.rows [] := h.stage.restart
    have fixed' : EvalFixed p H lib S base mT _ ((E.during s L).owning L.blocks) :=
      h.stage.fixed fixed.during
    have stack : s.stack = row.bytes :: stackItems front := by
      rw [← h.items, some, stackItems_snoc]
    rw [stack] at done
    dsimp only at done
    rw [some] at stage
    obtain ⟨header, last, few, source, -, short⟩ := stage.top fixed'
    have versionAt := holdT.all.2.2.2.2.2.2.1
    have ended := r26.trans (h.stage.stack.last.symm.trans last)
    by_cases bad : c.sigVersion = .tapscript ∧ row.bytes ≠ [] ∧ row.bytes ≠ [1]
    · rw [ite_eq_left bad] at done
      have write : DataAccess p.writable E.err 4 := err_write fixed
      obtain ⟨v, more, failed⟩ := ifRefused linked room holdT.all.1
        (versionAt.trans (around.tap.mpr bad.1)) r13 ended rfl few source
        (place_even h.stage.even front) header.first header.last short (stage.topSpan fixed').1
        header.data bad.2.1 bad.2.2 holdT.all.2.2.2.2.2.1
        (cell 336#64 L.altOut (by simp [EvalCall.cells, EvalCall.during]))
        (cell 344#64 (L.altOut + word (24 * L.altRows.length))
          (by simp [EvalCall.cells, EvalCall.during])) fixed.errSome write
      exact .code more (Between.failed (j := 0) fixed at_.exec h done holdT failed)
    rw [ite_eq_right bad] at done
    have minimal : E.version = 3#64 → row.bytes = [] ∨ row.bytes = [1] := fun tap => by
      by_contra none
      rw [not_or] at none
      exact bad ⟨around.tap.mp tap, none⟩
    obtain ⟨⟨pcW, g, mW⟩, more, pcW', link, r10, keptW, same⟩ := ifTest linked room holdT.all.1
      versionAt around.versions minimal
      (cell 56#64 E.flags (by simp [EvalCall.cells, EvalCall.during]))
      (by rw [around.flagsArg]; exact minimalPolicy _) r13 ended ((kept 11 (by decide)).trans code)
      holdT.all.2.2.2.1 rfl few source (place_even h.stage.even front) header.first header.last
      short (stage.topSpan fixed').1 header.data
    dsimp only at pcW' link r10 keptW same
    subst same
    have holdW : EvalHold (E.during s L) g := holdT.keep keptW
    refine .code more (stage.popCall (u := ⟨pcW, g, mW⟩) fixed' pcW' link r10
      (by split <;> decide) holdW fun v pcV holdV stageV => ?_)
    have between := h.resume (j := 0) (z := E.cursor) fixed at_.exec rfl stageV
    have linkedV := fixed.linked.work fixed.ses between.stage.work
    have depthV : readLE v.mem (E.sp + 96#64) 8 = word s.conditions.length :=
      stageV.cells (96#64, 8, ((E.during s L).owning L.blocks).depth) (by simp [EvalCall.cells])
    have closedV : v.regs 24 = closedWord (.ofList s.conditions) :=
      holdV.all.2.2.2.2.2.2.2.2.2.1
    have holdV : EvalHold (E.during { s with stack := stackItems front, opCount := s.opCount }
      (L.main L.old L.room L.last L.out L.cap front)) v.regs := holdV
    generalize branchValue op (castToBool row.bytes) = bit at done pcV
    obtain ⟨pcU, x, heap⟩ := v
    dsimp only at *
    subst pcV
    cases bit with
    | true =>
      obtain ⟨⟨pcZ, z, mZ⟩, path3, pcZ', keptZ, z26, z13, same⟩ := ifTaken linkedV
        holdV.all.2.2.2.1 read fixed.vecEven between.stage.stack.first between.stage.stack.last
      dsimp only at pcZ' keptZ z26 z13 same
      subst same
      refine .code path3 (openBranch (u := ⟨pcZ, z, mZ⟩) fixed at_.exec between (bit := true) open_
        pcZ' (holdV.branch (fun j mem _ => keptZ j mem) ?_) z13 z26 done)
      rw [closedWord_cons, run]
      exact (keptZ 24 (by decide)).trans closedV
    | false =>
      obtain ⟨⟨pcZ, z, mZ⟩, path3, pcZ', keptZ, z24, z26, z13, same⟩ := ifClosed linkedV room
        holdV.all.1 holdV.all.2.2.2.1 read fixed.vecEven between.stage.stack.first
        between.stage.stack.last depthV
      dsimp only at pcZ' keptZ z24 z26 z13 same
      subst same
      refine .code path3 (openBranch (u := ⟨pcZ, z, mZ⟩) fixed at_.exec between (bit := false) open_
        pcZ' (holdV.branch keptZ ?_) z13 z26 done)
      rw [closedWord_cons, run]
      exact z24

end BtcLean.Impl.ISA.RV64.CoreEval
