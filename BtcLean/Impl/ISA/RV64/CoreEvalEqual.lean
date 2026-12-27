import BtcLean.Impl.ISA.RV64.CoreEvalCompare
import BtcLean.Impl.ISA.RV64.CoreEvalEqualCode
import BtcLean.Impl.ISA.RV64.CoreEvalEqualPushCode
import BtcLean.Impl.ISA.RV64.CoreEvalOperands
import BtcLean.Impl.ISA.RV64.CoreEvalShort
import BtcLean.Impl.ISA.RV64.CoreEvalStackOpcode
import BtcLean.Impl.ISA.RV64.CoreEvalVerify

/-!
  # EQUAL and EQUALVERIFY on RV64

  Checked claims:
  * `equalRuns` and `equalVerifyRuns`: both opcodes have the result of the
    reference on every stack that passed the size check.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put_apply)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)
open BtcLean.Script.Interpreter (encodeBool)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {cell old out : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k n room cap op : Nat} {last : List UInt8} {rows : List StackRow} {row second : StackRow}
  {u : State} {post : State → Prop} {bit : Bool}

/-- What follows the test of an answer. The opcode `plain` goes on with the
answer, and its other form fails with the status `code` if it is false. -/
def Answering (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base start : Memory) (E : EvalCall)
    (mine : List (Word × Nat)) (k n plain code op : Nat) (bit : Bool) (rest : List (List UInt8)) :
    Prop :=
  if op = plain then Checking p H lib post S base start E mine k n (encodeBool bit :: rest)
  else if bit then Checking p H lib post S base start E mine k n rest
  else Failing p H lib post S base start E mine k code

/-- The answer is on the stack. -/
private theorem equalFinish (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k u.mem n old room last out cap (rows ++ [row]) [])
    (bytes : row.bytes = encodeBool bit) (site : AnswerDone E (evalEntry + 6420) bit u)
    (named : op = 0x87 ∨ op = 0x88) (opcode : readLE u.mem (E.sp + 204#64) 4 = word op)
    (next : Answering p H lib post S base start E mine k n 0x87 11 op bit (stackItems rows)) :
    Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.work
  obtain ⟨hold, regs, pc⟩ := site
  simp only [Regs, answerLeft, List.forall_mem_cons] at regs
  obtain ⟨r8, r20, -⟩ := regs
  obtain ⟨w, path, same, holdW, r20W, r8W, pcW⟩ :=
    equalEnd linked (fixed.frame.room fixed.ses) hold named opcode
  rw [← pc] at path
  refine .code path ?_
  rw [r20] at r20W
  rw [r8] at r8W
  unfold Answering at next
  by_cases plain : op = 0x87
  · rw [ite_eq_left plain] at pcW next
    refine Checking.counted fixed (same.symm ▸ h) ⟨pcW, holdW⟩ r20W ?_
    rwa [stackItems_snoc, bytes]
  · rw [ite_eq_right plain] at pcW next
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte] at next
      rw [ite_eq_left (show u.regs 8 = 0 from r8)] at pcW
      have cell (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ E.cells) :
          readLE u.mem (E.sp + o) i = w := h.cells _ mem
      obtain ⟨t, path, failed⟩ := equalFailed (r := w.regs)
        (altLo := E.altFirst) (altHi := E.altLast) (same.symm ▸ linked)
        (fixed.frame.room fixed.ses) holdW (same ▸ cell 336#64 8 _ (by simp [EvalCall.cells]))
        (same ▸ cell 344#64 8 _ (by simp [EvalCall.cells])) r8W fixed.errSome
        (err_write fixed)
      rw [← pcW] at path
      exact .code path (next.next (j := 0) fixed (same.symm ▸ h) holdW failed (by decide))
    · simp only [↓reduceIte] at next
      rw [ite_eq_right (by rw [r8]; decide)] at pcW
      exact verifyPop fixed (same.symm ▸ h) ⟨pcW, holdW⟩ r20W next

/-- Both operands are removed, and the answer is pushed. -/
private theorem equalRemove (answers : Answers p H S base)
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine (k + 2) u.mem n old room last out cap
      (rows ++ [second] ++ [row]) []) (few : rows.length ≤ 4000000)
    (site : EvalSite E (evalEntry + 6194) u)
    (r25 : u.regs 25 = out) (r26 : u.regs 26 = nextPlace out rows + 48#64)
    (regs : Regs (answerLeft bit) u.regs)
    (named : op = 0x87 ∨ op = 0x88) (opcode : readLE u.mem (E.sp + 204#64) 4 = word op)
    (next : Answering p H lib post S base start E mine k n 0x87 11 op bit (stackItems rows)) :
    Served p lib post u := by
  have readVec : Span p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  have writeVec : Span p.writable E.vec 24 :=
    span_part fixed.ses.write fixed.inside fixed.ses.gap
  have up : nextPlace out (rows ++ [second]) = nextPlace out rows + 24#64 := by
    rw [nextPlace, nextPlace, BitVec.add_assoc, List.length_append, List.length_singleton]
    exact congrArg (out + ·) (X86.Counts.add (24 * rows.length) 24).symm
  have free : rows.length < cap := by
    have := h.stack.fits
    simp only [List.length_append, List.length_singleton] at this
    omega
  have quiet : Quiet [] 204#64 4 := by decide
  have pushed (v : State) (hold : EvalHold E v.regs) (regs : Regs (answerLeft bit) v.regs)
      (pc : v.pc = evalEntry + 6274) (r25 : v.regs 25 = nextPlace out rows)
      (code : readLE v.mem (E.sp + 204#64) 4 = word op)
      (stage : Stage H S base start E mine (k + 2) v.mem n old room last out cap rows []) :
      Served p lib post v := by
    obtain ⟨ptr, static⟩ := answers bit
    have source := stage.answerItem fixed static (answer_even bit)
    have size := answer_length bit
    refine (stage.spacious free).append (os := [(120#64, 8)]) (spill := [(120#64, 8, word _)]) fixed
      source (by rw [size]; cases bit <;> decide) (few.trans (by decide)) ?_
      (equalAppend size hold (List.forall_mem_cons.mpr ⟨r25, regs⟩) pc readVec fixed.vecEven)
      fun w array more a done keep stageW => ?_
    · exact ⟨List.forall_mem_singleton.mpr ⟨by decide, by decide,
        (static.away.mono (fixed.frame.slot 120#64 8 (by decide)))⟩,
        List.forall_mem_singleton.mpr ⟨by dsimp only; decide, by dsimp only; decide⟩⟩
    · refine equalFinish fixed stageW rfl done named
        ((stage.slotKept fixed keep (by decide) (by decide)).trans code) next
  have removed (v : State) (hold : EvalHold E v.regs) (regs : Regs (answerLeft bit) v.regs)
      (pc : v.pc = evalEntry + 6234) (r25 : v.regs 25 = out)
      (r15 : v.regs 15 = nextPlace out rows + 24#64)
      (code : readLE v.mem (E.sp + 204#64) 4 = word op)
      (stage : Stage H S base start E mine (k + 2) v.mem n old room last out cap
        (rows ++ [second]) []) : Served p lib post v := by
    have linked := fixed.linked.work fixed.ses stage.work
    obtain ⟨header, -, few, source, -, -⟩ := stage.top fixed
    refine stage.popped (os := []) (vals := answerLeft bit) (back := evalEntry + 6270)
      (Q := fun t => t.pc = evalEntry + 6274 ∧ t.regs 25 = nextPlace out rows) fixed (by decide)
      (by simp [answerLeft, saved]) (by simp) (by simp) (by simp) ?_ ?_ ?_
    · refine runThen (pc ▸ equalSecond linked hold (end_differs rfl few).1 regs r25 r15 writeVec
        fixed.vecEven source (place_even stage.even rows) (stage.topVec fixed) header.first
        header.stop) ?_
      rintro t ⟨same, holdT, regsT, rest⟩
      refine ⟨t, .refl, ?_, ?_, holdT, regsT, rest⟩
      · rw [same]
        exact .store (off := 0) List.mem_cons_self (by decide) (BitVec.add_zero _).symm _ _
      · rw [same]
        exact X86.StackReads.eight _ _ _
    · intro t done holdT regsT same stageT
      exact pushed t holdT regsT done.1 done.2 ((same.1 _ _ quiet).trans code) stageT
    · intro z pcZ holdZ regsZ same stageZ
      obtain ⟨t, path, pcT, memT, regsT, r25⟩ := equalRemoved (r := z.regs)
        (fixed.linked.work fixed.ses stageZ.work) holdZ readVec fixed.vecEven
      rw [← pcZ] at path
      exact .code path (pushed t (holdZ.keep fun j mem => regsT j (by
          rintro rfl
          simp [evalKept] at mem))
        (fun v mem => (regsT v.1 (by
          simp only [answerLeft, List.mem_cons, List.not_mem_nil, or_false] at mem
          rcases mem with rfl | rfl <;> simp)).trans (regsZ v mem)) pcT
        (r25.trans stageZ.stack.last) (memT ▸ (same.1 _ _ quiet).trans code) (memT ▸ stageZ))
  have linked := fixed.linked.work fixed.ses h.work
  obtain ⟨header, -, few, source, -, -⟩ := h.top fixed
  refine h.popped (os := []) (vals := answerLeft bit) (back := evalEntry + 6228)
    (Q := fun t => t.pc = evalEntry + 6234 ∧ t.regs 15 = nextPlace out (rows ++ [second]) ∧
      t.regs 25 = out) fixed (by decide)
    (by simp [answerLeft, saved]) (by simp) (by simp) (by simp) ?_ ?_ ?_
  · refine runThen (site.pc ▸ equalFirst linked site.hold (end_differs rfl few).1 regs r25
      (r26.trans (by
        change _ = nextPlace out (rows ++ [second]) + 24#64
        rw [up, BitVec.add_assoc]
        rfl)) writeVec
      fixed.vecEven source (place_even h.even _) (h.topVec fixed) header.first
      header.stop) ?_
    rintro t ⟨same, holdT, regsT, rest⟩
    refine ⟨t, .refl, ?_, ?_, holdT, regsT, rest⟩
    · rw [same]
      exact .store (off := 0) List.mem_cons_self (by decide) (BitVec.add_zero _).symm _ _
    · rw [same]
      exact X86.StackReads.eight _ _ _
  · intro t done holdT regsT same stageT
    exact removed t holdT (regsT) done.1 done.2.2
      (done.2.1.trans up) ((same.1 _ _ quiet).trans opcode) stageT
  · intro z pcZ holdZ regsZ same stageZ
    obtain ⟨t, path, pcT, memT, regsT, r15, r25⟩ := equalBetween (r := z.regs)
      (fixed.linked.work fixed.ses stageZ.work) holdZ readVec fixed.vecEven
    rw [← pcZ] at path
    exact .code path (removed t (holdZ.keep fun j mem => regsT j (by
        rintro rfl
        simp [evalKept] at mem) (by
        rintro rfl
        simp [evalKept] at mem))
      (fun v mem => (regsT v.1 (by
        simp only [answerLeft, List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl <;> simp) (by
        simp only [answerLeft, List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl <;> simp)).trans (regsZ v mem)) pcT
      (r25.trans stageZ.stack.first) (r15.trans (stageZ.stack.last.trans up))
      (memT ▸ (same.1 _ _ quiet).trans opcode) (memT ▸ stageZ))

/-- The EQUAL handler from its first instruction to the end of the opcode. -/
theorem equalOpcode (compare : lib.Covers (compareLibrary p)) (answers : Answers p H S base)
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine (k + 2) u.mem n old room last out cap
      (rows ++ [second] ++ [row]) []) (few : rows.length ≤ 4000000)
    (site : EvalSite E (evalEntry + 1994) u) (one : u.regs 8 = 1)
    (named : op = 0x87 ∨ op = 0x88) (opcode : readLE u.mem (E.sp + 204#64) 4 = word op)
    (next : Answering p H lib post S base start E mine k n 0x87 11 op
      (decide (second.bytes = row.bytes)) (stackItems rows)) : Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.work
  have readVec : Span p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  have up : nextPlace out (rows ++ [second]) = nextPlace out rows + 24#64 := by
    rw [nextPlace, nextPlace, BitVec.add_assoc, List.length_append, List.length_singleton]
    exact congrArg (out + ·) (X86.Counts.add (24 * rows.length) 24).symm
  obtain ⟨header, end_, -, source, -, short⟩ := h.top fixed
  rw [up] at header end_ source
  rw [BitVec.add_assoc] at end_
  have header' := h.stack.rows rows.length (by simp)
  have source' := h.header fixed (i := rows.length) (by simp)
  simp only [List.append_assoc, List.singleton_append, List.getElem_append_right le_rfl,
    Nat.sub_self, List.getElem_cons_zero] at header'
  have short' := h.short second (by simp)
  have last8 := header.last
  rw [BitVec.add_assoc] at last8
  have shape := h.span fixed (row := second) (by simp)
  have shape' := h.span fixed (row := row) (by simp)
  obtain ⟨v, path, pcV, memV, holdV, r8, r20, r25, r26, r15⟩ := equalFound linked site.hold one
    readVec fixed.vecEven (fixed.third.now h.work) fixed.third.read h.stack.first end_ rfl
    (by omega)
  rw [← site.pc] at path
  refine .code path ?_
  obtain ⟨w, path, memW, holdW, regs, rest⟩ := equalSizes (memV.symm ▸ linked) holdV r8 r25 r26 r15
    rfl (by omega) source' source (place_even h.even rows) (memV.symm ▸ header'.first)
    (memV.symm ▸ header'.last) (memV.symm ▸ header.first) (memV.symm ▸ last8) short' short
  rw [← pcV] at path
  refine .code path ?_
  rw [memV] at memW
  rw [← memW] at h opcode
  simp only [Regs, List.forall_mem_cons] at regs
  obtain ⟨r20W, r25W, r26W, -⟩ := regs
  rw [r20] at r20W
  by_cases ask : second.bytes.length = row.bytes.length ∧ second.bytes.length ≠ 0
  · rw [ite_eq_left ask] at rest
    obtain ⟨pcW, link, x10, x11, x12⟩ := rest
    refine h.compare compare fixed ⟨pcW, rfl, link, holdW.all.1, fun _ _ => rfl⟩ (by decide)
      (by omega) x10 x11 x12 shape (ask.1 ▸ shape') fun z siteZ answer keep stage => ?_
    have linkedZ := fixed.linked.work fixed.ses stage.work
    obtain ⟨t, path, pcT, memT, regsT, r8T⟩ := equalAnswer (r := z.regs) linkedZ
    rw [← siteZ.pc] at path
    have both : z.regs 10 = 0 ↔ second.bytes = row.bytes := by
      have d1 := header'.data
      have d2 := header.data
      rw [memW, d1, ask.1, d2] at answer
      exact answer
    have code : readLE t.mem (E.sp + 204#64) 4 = word op := by
      rw [memT]
      refine (keep.read (Clear.apart (r := (E.sp + 204#64, 4))
        (List.forall_mem_singleton.mpr ?_))).trans opcode
      exact (show SlotsApart (18446744073709547520#64, 4096) (204#64, 4) by decide).spots
    have kept (j : Nat) (mem : j ∈ saved) (other : j ≠ 8) : t.regs j = w.regs j :=
      (regsT j other (by
        rintro rfl
        simp [saved] at mem)).trans (siteZ.kept j mem)
    refine .code path (equalRemove answers fixed (memT.symm ▸ stage) few ⟨pcT, ?_⟩
      ((kept 25 (by simp [saved]) (by decide)).trans r25W)
      ((kept 26 (by simp [saved]) (by decide)).trans r26W)
      (List.forall_mem_cons.mpr ⟨r8T.trans ?_,
        List.forall_mem_singleton.mpr ((kept 20 (by simp [saved]) (by decide)).trans r20W)⟩)
      named code next)
    · refine (holdW.back siteZ).keep fun j mem => regsT j ?_ ?_ <;>
        (rintro rfl; simp [evalKept] at mem)
    · by_cases same : second.bytes = row.bytes
      · rw [ite_eq_left (both.mpr same)]
        simp [same, answerBit]
      · rw [ite_eq_right fun eq => same (both.mp eq)]
        simp [same, answerBit]
  · rw [ite_eq_right ask] at rest
    refine equalRemove answers fixed h few ⟨rest.1, holdW⟩ r25W r26W
      (List.forall_mem_cons.mpr ⟨rest.2.trans ?_, List.forall_mem_singleton.mpr r20W⟩) named opcode
      next
    by_cases eq : second.bytes.length = row.bytes.length
    · have zero : second.bytes.length = 0 := by
        by_contra some
        exact ask ⟨eq, some⟩
      have both : second.bytes = row.bytes := by
        rw [List.length_eq_zero_iff.mp zero, List.length_eq_zero_iff.mp (eq.symm.trans zero)]
      simp [both, answerBit]
    · have other : second.bytes ≠ row.bytes := fun same => eq (congrArg _ same)
      simp [eq, other, answerBit]

/-- A stack has at most one element, or two operands on top. -/
theorem two_rows (rows : List StackRow) :
    rows.length ≤ 1 ∨ ∃ front second row, rows = front ++ [second] ++ [row] := by
  rcases List.eq_nil_or_concat' rows with rfl | ⟨rest, row, rfl⟩
  · exact .inl (by simp)
  rcases List.eq_nil_or_concat' rest with rfl | ⟨front, second, rfl⟩
  · exact .inl (by simp)
  · exact .inr ⟨front, second, row, rfl⟩

/-- OP_EQUAL. -/
theorem equalRuns : StackRuns 2 0x87 := by
  intro p H lib S base start cell E table tx cache ctx c encode pair mine k old room data out cap
    rows next s u post around at_ _ done
  have h := at_.stage
  have few := at_.few
  have site : EvalSite E (evalEntry + 1994) u := at_.site
  change StackHandled p H lib post S base start E mine k
    (Script.Interpreter.equal false s) at done
  unfold Script.Interpreter.equal at done
  rw [← at_.items] at done
  rcases two_rows rows with short | ⟨front, second, row, rfl⟩
  · refine missingTwo (o := 1994) around.fixed h short (by decide) site ?_
    match rows, short with
    | [], _ => exact done
    | [_], _ => exact done
  · rw [stackItems_snoc, stackItems_snoc] at done
    simp only [List.length_append, List.length_singleton] at few
    refine equalOpcode around.services.compare around.services.answers around.fixed h (by omega)
      site at_.one (.inl rfl) at_.opcode ?_
    rw [Answering, ite_eq_left rfl]
    exact done

/-- OP_EQUALVERIFY. -/
theorem equalVerifyRuns : StackRuns 2 0x88 := by
  intro p H lib S base start cell E table tx cache ctx c encode pair mine k old room data out cap
    rows next s u post around at_ _ done
  have h := at_.stage
  have few := at_.few
  have site : EvalSite E (evalEntry + 1994) u := at_.site
  change StackHandled p H lib post S base start E mine k
    (Script.Interpreter.equal true s) at done
  unfold Script.Interpreter.equal at done
  rw [← at_.items] at done
  rcases two_rows rows with short | ⟨front, second, row, rfl⟩
  · refine missingTwo (o := 1994) around.fixed h short (by decide) site ?_
    match rows, short with
    | [], _ => exact done
    | [_], _ => exact done
  · rw [stackItems_snoc, stackItems_snoc] at done
    simp only [List.length_append, List.length_singleton] at few
    refine equalOpcode around.services.compare around.services.answers around.fixed h (by omega)
      site at_.one (.inr rfl) at_.opcode ?_
    rw [Answering, ite_eq_right (by decide)]
    by_cases same : second.bytes = row.bytes
    · simp only [same, decide_true, ↓reduceIte] at done ⊢
      exact done
    · simp only [same, decide_false, ↓reduceIte] at done ⊢
      exact done

end BtcLean.Impl.ISA.RV64.CoreEval
