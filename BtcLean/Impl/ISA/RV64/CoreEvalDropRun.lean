import BtcLean.Impl.ISA.RV64.CoreEvalEqual
import BtcLean.Impl.ISA.RV64.CoreEvalPopped
import BtcLean.Impl.ISA.RV64.CoreEvalStackOpcode
import BtcLean.Impl.ISA.RV64.CoreEvalTwoDropCode

/-!
  # OP_DROP and OP_2DROP on RV64

  Checked claims:
  * `Stage.shortened`: after the code has removed the top header the block of
    the element is released, and the rest of the stack is in place.
  * `dropRuns` and `twoDropRuns`: both opcodes have the result of the
    reference. If an element is missing they fail with the status 17.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {cell old out back pc : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k n room cap : Nat} {last : List UInt8} {rows : List StackRow}
  {row : StackRow} {u : State} {r : Nat → Word} {post Q : State → Prop}

/-- The code counts the elements and goes to the size check. -/
theorem Checking.done (h : Stage H S base start E mine k m n old room last out cap rows [])
    (hold : EvalHold E r)
    (run : CheckedArrives p ⟨pc, r, m⟩ (Counted r E.altLast E.altFirst rows.length m))
    (next : Checking p H lib post S base start E mine k n (stackItems rows)) :
    Served p lib post ⟨pc, r, m⟩ := by
  obtain ⟨t, path, pcT, kept, r25, r26, r20, r12, same⟩ := run
  exact .code path (next t old room last out cap rows ⟨pcT, hold.keep kept⟩ r25 r26 r20 r12 rfl
    (same.symm ▸ h))

/-- The top header is gone. The block of the element is released. -/
theorem Stage.shortened (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k u.mem n old room last out cap (rows ++ [row]) [])
    (hold : EvalHold E u.regs) (even : back.toNat % 2 = 0)
    (run : CheckedArrives p u
      (Shortened u.regs u.mem E.vec (nextPlace out rows) row.ptr row.cap back Q))
    (none : ∀ t, Q t → EvalHold E t.regs →
      Stage H S base start E mine k t.mem n old room last out cap rows [] → Served p lib post t)
    (some : ∀ t, t.pc = back → EvalHold E t.regs →
      Stage H S base start E mine k t.mem n old room last out cap rows [] → Served p lib post t) :
    Served p lib post u := by
  refine h.popped (os := []) (temp := []) (vals := []) (back := back) (Q := Q) fixed even (by simp)
    (by simp) (by simp) (by simp) ?_ (fun t q hold _ _ stage => none t q hold stage)
    (fun t pc hold _ _ stage => some t pc hold stage)
  obtain ⟨t, path, same, kept, rest⟩ := run
  refine ⟨t, path, ?_, ?_, hold.keep kept, by simp [Regs], rest⟩
  · rw [same]
    exact storeLE_changes
  · rw [same, X86.StackReads.eight]

/-- The top element is removed with the code of OP_DROP. -/
theorem Stage.dropTop (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k u.mem n old room last out cap (rows ++ [row]) [])
    (hold : EvalHold E u.regs)
    (run : CheckedArrives p u (Shortened u.regs u.mem E.vec (nextPlace out rows) row.ptr row.cap
      (evalEntry + 2678) fun t =>
        t.pc = evalEntry + 2682 ∧ t.regs 15 = nextPlace out rows ∧ t.regs 13 = out))
    (next : Checking p H lib post S base start E mine k n (stackItems rows)) :
    Served p lib post u := by
  have room' := fixed.frame.room fixed.ses
  have read := span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  have few := (h.top fixed).2.2.1
  refine h.shortened fixed hold (by decide) run ?_ ?_
  · rintro ⟨pc, q, m'⟩ ⟨pcT, r15, r13⟩ hold stage
    dsimp only at *
    subst pcT
    exact Checking.done stage hold (dropCounted (fixed.linked.work fixed.ses stage.work) room'
      hold.all.1 r13 r15 (by omega) (stage.cells (336#64, 8, E.altFirst) (by simp [EvalCall.cells]))
      (stage.cells (344#64, 8, E.altLast) (by simp [EvalCall.cells])) (fixed.third.now stage.work)
      fixed.third.read) next
  · rintro ⟨pc, q, m'⟩ pcT hold stage
    dsimp only at *
    subst pcT
    exact Checking.done stage hold (dropBack (fixed.linked.work fixed.ses stage.work) room'
      hold.all.1 hold.all.2.2.2.1 read fixed.vecEven stage.stack.first stage.stack.last (by omega)
      (stage.cells (336#64, 8, E.altFirst) (by simp [EvalCall.cells]))
      (stage.cells (344#64, 8, E.altLast) (by simp [EvalCall.cells])) (fixed.third.now stage.work)
      fixed.third.read) next

/-- OP_DROP. -/
theorem dropRuns : StackRuns 0 0x75 := by
  intro p H lib S base start cell E table tx cache ctx c encode pair mine k old room data out cap
    rows next s u post around at_ _ done
  have fixed := around.fixed
  have h := at_.stage
  have site : EvalSite E (evalEntry + 2640) u := at_.site
  have linked := fixed.linked.work fixed.ses h.work
  have room' := fixed.frame.room fixed.ses
  have read := span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  have write := span_part fixed.ses.write fixed.inside fixed.ses.gap
  have writeErr : DataAccess p.writable E.err 4 := err_write fixed
  change StackHandled p H lib post S base start E mine k
    (Script.Interpreter.applyShuffle .drop s) at done
  unfold Script.Interpreter.applyShuffle at done
  rw [← at_.items] at done
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  have regs := hold.all
  rcases List.eq_nil_or_concat' rows with rfl | ⟨front, row, rfl⟩
  · obtain ⟨t, path, failed⟩ := dropNothing linked room' regs.1 regs.2.2.2.1 read fixed.vecEven
      h.stack.first (h.stack.last.trans (by simp)) regs.2.2.2.2.2.1
      (h.cells (336#64, 8, E.altFirst) (by simp [EvalCall.cells]))
      (h.cells (344#64, 8, E.altLast) (by simp [EvalCall.cells])) fixed.errSome writeErr
    exact .code path (Failing.next (j := 0) done fixed h hold failed (by decide))
  rw [stackItems_snoc] at done
  obtain ⟨header, ended, few, source, -, -⟩ := h.top fixed
  exact h.dropTop fixed hold (dropFirst linked regs.2.2.2.1 read write fixed.vecEven h.stack.first
    ended rfl few source (place_even h.even front) (h.topVec fixed) header.first header.stop) done

/-- The second half of OP_2DROP removes one element. -/
private theorem twoDropRest (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k u.mem n old room last out cap (rows ++ [row]) [])
    (site : EvalSite E (evalEntry + 3096) u) (r13 : u.regs 13 = nextPlace out rows + 24#64)
    (r14 : u.regs 14 = out)
    (next : Checking p H lib post S base start E mine k n (stackItems rows)) :
    Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.work
  have room' := fixed.frame.room fixed.ses
  have read := span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  have write := span_part fixed.ses.write fixed.inside fixed.ses.gap
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  obtain ⟨header, -, few, source, -, -⟩ := h.top fixed
  refine h.shortened fixed hold (by decide) (twoDropSecond linked hold.all.2.2.2.1 write
    fixed.vecEven r14 r13 rfl few source (place_even h.even rows) (h.topVec fixed)
    header.first header.stop) ?_ ?_
  · rintro ⟨pc, q, m'⟩ ⟨pcT, r15, r14⟩ hold stage
    dsimp only at *
    subst pcT
    exact Checking.done stage hold (twoDropCounted (fixed.linked.work fixed.ses stage.work) room'
      hold.all.1 r14 r15 (by omega) (stage.cells (336#64, 8, E.altFirst) (by simp [EvalCall.cells]))
      (stage.cells (344#64, 8, E.altLast) (by simp [EvalCall.cells])) (fixed.third.now stage.work)
      fixed.third.read) next
  · rintro ⟨pc, q, m'⟩ pcT hold stage
    dsimp only at *
    subst pcT
    exact Checking.done stage hold (twoDropBack (fixed.linked.work fixed.ses stage.work) room'
      hold.all.1 hold.all.2.2.2.1 read fixed.vecEven stage.stack.first stage.stack.last (by omega)
      (stage.cells (336#64, 8, E.altFirst) (by simp [EvalCall.cells]))
      (stage.cells (344#64, 8, E.altLast) (by simp [EvalCall.cells])) (fixed.third.now stage.work)
      fixed.third.read) next

/-- OP_2DROP. -/
theorem twoDropRuns : StackRuns 0 0x6d := by
  intro p H lib S base start cell E table tx cache ctx c encode pair mine k old room data out cap
    rows next s u post around at_ _ done
  have fixed := around.fixed
  have h := at_.stage
  have site : EvalSite E (evalEntry + 3040) u := at_.site
  have linked := fixed.linked.work fixed.ses h.work
  have room' := fixed.frame.room fixed.ses
  have read := span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  have write := span_part fixed.ses.write fixed.inside fixed.ses.gap
  have writeErr : DataAccess p.writable E.err 4 := err_write fixed
  change StackHandled p H lib post S base start E mine k
    (Script.Interpreter.applyShuffle .twoDrop s) at done
  unfold Script.Interpreter.applyShuffle at done
  rw [← at_.items] at done
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  have regs := hold.all
  rcases two_rows rows with few | ⟨front, second, row, rfl⟩
  · obtain ⟨t, path, failed⟩ := twoDropShort linked room' regs.1 regs.2.2.2.1 read fixed.vecEven
      h.stack.first h.stack.last few regs.2.2.2.2.2.1
      (h.cells (336#64, 8, E.altFirst) (by simp [EvalCall.cells]))
      (h.cells (344#64, 8, E.altLast) (by simp [EvalCall.cells])) fixed.errSome writeErr
    have done : Failing p H lib post S base start E mine k 17 := by
      match rows, few with
      | [], _ => exact done
      | [_], _ => exact done
    exact .code path (Failing.next (j := 0) done fixed h hold failed (by decide))
  rw [stackItems_snoc, stackItems_snoc] at done
  obtain ⟨header, ended, few, source, -, -⟩ := h.top fixed
  have pos : 0 < (front ++ [second]).length := by simp
  refine h.shortened fixed hold (by decide) (twoDropFirst linked regs.2.2.2.1 read write
    fixed.vecEven h.stack.first ended rfl pos few source (place_even h.even _) (h.topVec fixed)
    header.first header.stop) ?_ ?_
  · rintro t ⟨pcT, r13, r14⟩ hold stage
    exact twoDropRest fixed stage ⟨pcT, hold⟩ 
      (r13.trans (stage.stack.last.symm.trans (stage.top fixed).2.1)) r14 done
  · rintro ⟨pc, q, m'⟩ pcT hold stage
    dsimp only at *
    subst pcT
    obtain ⟨t, path, pcT, kept, r13, r14, same⟩ := twoDropBetween
      (fixed.linked.work fixed.ses stage.work) hold.all.2.2.2.1 read fixed.vecEven
      stage.stack.first (stage.top fixed).2.1
    exact .code path (twoDropRest fixed (same.symm ▸ stage) ⟨pcT, hold.keep kept⟩ r13 r14 done)

end BtcLean.Impl.ISA.RV64.CoreEval
