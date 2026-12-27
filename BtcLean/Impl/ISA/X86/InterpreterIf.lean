import BtcLean.Impl.ISA.X86.InterpreterBranch
import BtcLean.Impl.ISA.X86.InterpreterIfTest
import BtcLean.Impl.ISA.X86.InterpreterPopCall
import BtcLean.Impl.ISA.X86.InterpreterSize

/-!
  # OP_IF and OP_NOTIF on x86-64

  In a branch that runs the opcodes remove the top element, and its value
  decides if the new branch runs. In a skipped branch they open another
  skipped branch and leave the stack alone.

  Checked claims:
  * `ifRuns`: both opcodes have the result of the reference, also in a
    skipped branch and with an empty stack.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (handle)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (ConditionStack Context ExecState Opcode castToBool)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs : Word} {E : EvalCall} {mine : List (Word × Nat)} {k : Nat}
  {s : ExecState} {L : Layout} {u : State} {post : State → Prop} {bit : Bool} {op : UInt8}

/-- The new conditional is counted and the loop goes on. The variable for the
first false conditional already has its new value. -/
private theorem openBranch (fixed : EvalFixed p H lib S base start fs E) (exec : EvalExec S E)
    (h : Between H S base start E mine k m s L) (few : s.conditions.length < 4000000)
    (keep : Changes (spots E.sp [(112#64, 4)]) m u.mem)
    (closed : readLE u.mem (E.sp + 112#64) 4 = closedWord (.ofList (bit :: s.conditions)))
    (site : EvalSite fs E (evalEntry + 3781) u)
    (ended : u.regs 3 = L.out + word (24 * L.rows.length))
    (done : Handled p H lib post S base start fs E mine k
      (.ok { s with conditions := bit :: s.conditions })) : Served p lib post u := by
  have linked := fixed.linked.work fixed.ses (fixed.frame.changes h.stage.work keep (by decide))
  have room := fixed.frame.room fixed.ses (by decide)
  have read : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  have cell (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ (E.during s L).cells)
      (far : SlotsApart (112#64, 4) (o, i)) : readLE u.mem (E.sp + o) i = w :=
    (keep.read (Clear.apart (r := (E.sp + o, i)) fun q mem' =>
      spots_apart (zs := [(o, i)]) (fun a mem z mem' => List.mem_singleton.mp mem' ▸
        List.mem_singleton.mp mem ▸ far) q mem' _ (by simp [spots]))).trans (h.stage.cells _ mem)
  have depth := cell 96#64 4 (E.during s L).depth (by simp [EvalCall.cells]) (by decide)
  have alt := cell 320#64 8 L.altOut (by simp [EvalCall.cells, EvalCall.during]) (by decide)
  have altEnd := cell 328#64 8 (L.altOut + word (24 * L.altRows.length))
    (by simp [EvalCall.cells, EvalCall.during]) (by decide)
  have vecAt := cell 160#64 8 E.vec (by simp [EvalCall.cells, EvalCall.during]) (by decide)
  change readLE u.mem _ 4 = word s.conditions.length at depth
  have whole : Changes (spots E.sp [(96#64, 4), (112#64, 4)]) m
      (storeLE 4 u.mem (E.sp + 96#64) (word (s.conditions.length + 1))) :=
    (keep.mono (by simp [spots])).trans (by spot_changes)
  have first := (whole.read (Clear.apart (r := (E.vec, 8)) fun q mem => by
    have part : Part (E.vec, 8) (E.vec, 24) := by
      simpa using Part.at_ (s := (E.vec, 24)) 0 8 (by simp)
    rcases List.mem_pair.mp mem with rfl | rfl <;>
      exact (fixed.apart.mono (E.slot _ 4 (by decide))).mono_right part)).trans h.stage.stack.first
  have small := le_trans h.stage.stack.fits h.stage.stack.small
  obtain ⟨pc, r, f, heap, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, v, path, pcV, tlsV, topV, frameV, scriptV, r13, r15, r2, same⟩ := ifCounted (f := f)
    (fs := fsV) linked room top frame vecAt read first ended small alt altEnd depth
  refine .code path (done v L ⟨pcV, topV, frameV, scriptV.trans script, tlsV,
    path.direction.trans df⟩ r13 r15 r2 (h.branch fixed exec (same.symm ▸ whole) ?_ ?_))
  · rw [same, StackReads.four]
    exact Counts.low (n := s.conditions.length + 1) (by omega)
  · rw [same]
    stack_reads
    exact closed

/-- The rule for minimal operands is not a consensus rule. -/
private theorem minimalPolicy (flags : Script.Flags) :
    Eval.Consensus.argument flags &&& 8192#64 = 0#64 := by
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
  intro p H lib S base start fs E table tx cache ctx c encode pair mine k data next s L u post
    around at_ _ done
  rw [if_eq is] at done
  have fixed := around.fixed
  have h := at_.between.fewer
  have linked := fixed.linked.work fixed.ses h.stage.work
  have room := fixed.frame.room fixed.ses (by decide)
  have read : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  have cell (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ (E.during s L).cells) :
      readLE u.mem (E.sp + o) i = w := h.stage.cells _ mem
  have open_ : s.conditions.length < 4000000 := by
    have := at_.open_; have := at_.position; have := at_.inside; have := fixed.fits
    omega
  have closed := cell 112#64 4 (E.during s L).closed (by simp [EvalCall.cells])
  have vecAt := cell 160#64 8 E.vec (by simp [EvalCall.cells, EvalCall.during])
  change readLE u.mem _ 4 = closedWord (.ofList s.conditions) at closed
  have site := at_.site
  rw [show target op = evalEntry + 3754 by rcases is with rfl | rfl <;> decide] at site
  have code := at_.code
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, pcT, tlsT, regs, r0, r3, same⟩ := ifEnter (f := f) (fs := fsV) linked room
    frame vecAt read h.stage.stack.first h.stage.stack.last
  refine .code path ?_
  rw [closed, noneClosed_closedWord (by omega)] at pcT
  have siteT : EvalSite fsV E t.pc t := ⟨rfl, (regs 4 (by decide) (by decide)).trans top,
    (regs 5 (by decide) (by decide)).trans frame, (regs 12 (by decide) (by decide)).trans script,
    tlsT, path.direction.trans df⟩
  rw [pcT] at siteT
  cases run : s.conditions.all id with
  | false =>
    rw [run] at done siteT
    exact openBranch fixed at_.exec (same.symm ▸ h) open_ .refl
      (by rw [same, closed, closedWord_cons, run]; rfl) siteT r3 done
  | true =>
    rw [run] at done siteT pcT
    simp only [↓reduceIte] at done siteT pcT
    have linkedT := same.symm ▸ linked
    obtain ⟨pcU, q, g, mT, fsU⟩ := t
    dsimp only at *
    subst pcT tlsT same
    rcases List.eq_nil_or_concat' L.rows with none | ⟨front, row, some⟩
    · have empty : s.stack = [] := by rw [← h.items, none]; rfl
      rw [empty] at done
      obtain ⟨-, v, path2, failed⟩ := ifNothing (f := g) (fs := fsU) linked room siteT.top
        siteT.frame (by dsimp only; rw [r3, r0, none]; simp)
        (cell 152#64 8 E.err (by simp [EvalCall.cells, EvalCall.during]))
        (cell 320#64 8 L.altOut (by simp [EvalCall.cells, EvalCall.during]))
        (cell 328#64 8 (L.altOut + word (24 * L.altRows.length))
          (by simp [EvalCall.cells, EvalCall.during])) fixed.errSome (err_write fixed)
      exact .code path2 (Between.failed (j := 0) fixed at_.exec h done (siteT.script ▸ failed)
        (path2.direction.trans siteT.direction))
    have stage : Stage H S base mT ((E.during s L).owning L.blocks) (L.altBlocks ++ mine) k mT
        s.opCount L.old L.room L.last L.out L.cap L.rows [] := h.stage.restart
    have fixed' : EvalFixed p H lib S base mT fsU ((E.during s L).owning L.blocks) :=
      h.stage.fixed fixed.during
    have stack : s.stack = row.bytes :: stackItems front := by
      rw [← h.items, some, stackItems_snoc]
    rw [stack] at done
    dsimp only at done
    rw [some] at stage
    obtain ⟨header, last, few, source, -, short⟩ := stage.top fixed'
    have can := (stage.topSpan fixed').1
    have off : readLE mT (E.sp + 104#64) 4 &&& 8192#64 = 0#64 := by
      rw [cell 104#64 4 E.flags (by simp [EvalCall.cells, EvalCall.during]),
        around.flagsArg]
      exact minimalPolicy _
    have versionAt := cell 168#64 4 E.version (by simp [EvalCall.cells, EvalCall.during])
    have ended := r3.trans (h.stage.stack.last.symm.trans last)
    by_cases bad : c.sigVersion = .tapscript ∧ row.bytes ≠ [] ∧ row.bytes ≠ [1]
    · rw [ite_eq_left bad] at done
      obtain ⟨-, v, path2, failed⟩ := ifRefused (f := g) (fs := fsU) linked room siteT.top
        siteT.frame (versionAt.trans (around.tap.mpr bad.1)) r0 ended rfl few source header.first
        header.last short can header.data bad.2.1 bad.2.2
        (cell 152#64 8 E.err (by simp [EvalCall.cells, EvalCall.during]))
        (cell 320#64 8 L.altOut (by simp [EvalCall.cells, EvalCall.during]))
        (cell 328#64 8 (L.altOut + word (24 * L.altRows.length))
          (by simp [EvalCall.cells, EvalCall.during])) fixed.errSome (err_write fixed)
      exact .code path2 (Between.failed (j := 0) fixed at_.exec h done (siteT.script ▸ failed)
        (path2.direction.trans siteT.direction))
    rw [ite_eq_right bad] at done
    have minimal : E.version = 3#64 → row.bytes = [] ∨ row.bytes = [1] := fun tap => by
      by_contra none
      rw [not_or] at none
      exact bad ⟨around.tap.mp tap, none⟩
    obtain ⟨-, w, path2, call, arg⟩ := ifTest (f := g) (fs := fsU) linked room siteT.top
      siteT.frame vecAt versionAt around.versions minimal off r0 ended
      ((regs 6 (by decide) (by decide)).trans code) rfl few source header.first header.last short
      can header.data
    refine .code path2 (stage.popCall (row := row) fixed' call arg
      (path2.direction.trans siteT.direction) (by split <;> decide) fun v siteV stageV => ?_)
    have between := h.resume (j := 0) (z := E.cursor) fixed at_.exec rfl stageV
    have linkedV := fixed.linked.work fixed.ses between.stage.work
    have lastV := between.stage.stack.last
    have vecAtV : readLE v.mem (E.sp + 160#64) 8 = E.vec :=
      stageV.cells (160#64, 8, E.vec) (by simp [EvalCall.cells, EvalCall.during, EvalCall.owning])
    have closedV : readLE v.mem (E.sp + 112#64) 4 = closedWord (.ofList s.conditions) :=
      stageV.cells (112#64, 4, ((E.during s L).owning L.blocks).closed) (by simp [EvalCall.cells])
    have depthV : readLE v.mem (E.sp + 96#64) 4 = word s.conditions.length :=
      stageV.cells (96#64, 4, ((E.during s L).owning L.blocks).depth) (by simp [EvalCall.cells])
    have kept := calleeSaved_all.mp siteV.kept
    simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at kept
    have frameV := kept.2.1.trans siteT.frame
    have scriptV := kept.2.2.1.trans siteT.script
    have holdV := kept.1
    obtain ⟨pcU, x, e, heap, fsV⟩ := v
    obtain ⟨pcV, topV, -, tlsV, dfV⟩ := siteV
    generalize branchValue op (castToBool row.bytes) = bit at done pcV
    dsimp only at *
    subst pcV tlsV
    cases bit with
    | true =>
      obtain ⟨-, z, path3, pcZ, tlsZ, regsZ, r3Z, sameZ⟩ := ifTaken (f := e) (fs := fsV) linkedV
        holdV read lastV
      rw [← sameZ] at between closedV
      exact .code path3 (openBranch fixed at_.exec between (bit := true) open_ .refl
        (by rw [closedWord_cons, run]; exact closedV)
        ⟨pcZ, (regsZ 4 (by decide)).trans topV, (regsZ 5 (by decide)).trans frameV,
          (regsZ 12 (by decide)).trans scriptV, tlsZ, path3.direction.trans dfV⟩ r3Z done)
    | false =>
      have away : Clear (spots E.sp [(112#64, 4)]) (E.vec + 8#64) 8 :=
        Clear.apart (r := (E.vec + 8#64, 8)) (List.forall_mem_singleton.mpr
          ((fixed.apart.mono (E.slot 112#64 4 (by decide))).mono_right (vecEnd E)))
      obtain ⟨-, z, path3, pcZ, tlsZ, regsZ, r3Z, sameZ⟩ := ifClosed (f := e) (fs := fsV) linkedV
        room frameV vecAtV read ((storeLE_changes.read away).trans lastV) depthV (by omega)
      exact .code path3 (openBranch fixed at_.exec between (bit := false) open_
        (sameZ.symm ▸ storeLE_changes)
        (by
          rw [sameZ, closedWord_cons, run, StackReads.four]
          exact Counts.low (n := s.conditions.length) (by omega))
        ⟨pcZ, (regsZ 4 (by decide) (by decide)).trans topV,
          (regsZ 5 (by decide) (by decide)).trans frameV,
          (regsZ 12 (by decide) (by decide)).trans scriptV, tlsZ, path3.direction.trans dfV⟩ r3Z
        done)

end BtcLean.Impl.ISA.X86.Interpreter
