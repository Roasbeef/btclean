import BtcLean.Impl.ISA.X86.InterpreterAnswerPush
import BtcLean.Impl.ISA.X86.InterpreterEqualCode
import BtcLean.Impl.ISA.X86.InterpreterFailing
import BtcLean.Impl.ISA.X86.InterpreterHashCall
import BtcLean.Impl.ISA.X86.InterpreterVerify

/-!
  # EQUAL and EQUALVERIFY on x86-64

  Checked claims:
  * `equalOpcode`: EQUAL replaces two elements by the answer. EQUALVERIFY
    removes them or fails. Both use at most one request.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script.Interpreter (encodeBool)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs old out : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k n room cap op : Nat} {last : List UInt8} {rows : List StackRow} {row second : StackRow}
  {u : State} {post : State → Prop} {bit : Bool}

/-- What follows the comparison. EQUAL goes on with the answer. -/
def Compared (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base start : Memory) (fs : Word) (E : EvalCall)
    (mine : List (Word × Nat)) (k n op : Nat) (bit : Bool) (rest : List (List UInt8)) : Prop :=
  if op = 0x87 then Going p H lib post S base start fs E mine k n (encodeBool bit :: rest)
  else if bit then Checking p H lib post S base start fs E mine k n rest
  else Failing p H lib post S base start fs E mine k 11

/-- The answer is on the stack. -/
private theorem equalFinish (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k u.mem n old room last out cap (rows ++ [row]) [])
    (bytes : row.bytes = encodeBool bit) (site : EvalSite fs E (evalEntry + 18027) u)
    (answer : (u.regs 13).truncate 8 = if bit then 1#8 else 0#8)
    (named : op = 0x87 ∨ op = 0x88) (opcode : readLE u.mem (E.sp + 180#64) 4 = word op)
    (next : Compared p H lib post S base start fs E mine k n op bit (stackItems rows)) :
    Served p lib post u := by
  have room' := fixed.frame.room fixed.ses (by decide)
  have linked := fixed.linked.work fixed.ses h.work
  have cell (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ E.cells) :
      readLE u.mem (E.sp + o) i = w := h.cells _ mem
  have errAt := cell 152#64 8 E.err (by simp [EvalCall.cells])
  have alt := cell 320#64 8 E.altFirst (by simp [EvalCall.cells])
  have altEnd := cell 328#64 8 E.altLast (by simp [EvalCall.cells])
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, w, path, rest⟩ := equalEnd (f := f) (fs := fsV) linked room' top frame named opcode
    answer errAt fixed.errSome (err_write fixed) alt altEnd
  have dfW := path.direction.trans df
  refine .code path ?_
  unfold Compared at next
  by_cases plain : op = 0x87
  · rw [ite_eq_left plain] at rest next
    obtain ⟨pcW, tlsW, topW, frameW, scriptW, same⟩ := rest
    exact next w old room last out cap _ ⟨pcW, topW, frameW.trans frame, scriptW.trans script,
      tlsW, dfW⟩ (by rw [stackItems_snoc, bytes]) (same.symm ▸ h)
  · rw [ite_eq_right plain] at rest next
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte] at rest next
      rw [script] at rest
      exact next.next (j := 0) fixed h rest dfW (by decide)
    · simp only [↓reduceIte] at rest next
      obtain ⟨pcW, tlsW, regs, same⟩ := rest
      exact verifyPop fixed (same.symm ▸ h) ⟨pcW, regs ▸ top, regs ▸ frame, regs ▸ script, tlsW,
        dfW⟩ next

/-- Both operands are removed, and the answer is pushed. -/
private theorem equalRemove (answers : Answers p H S base)
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine (k + 1) u.mem n old room last out cap
      (rows ++ [second] ++ [row]) [])
    (site : EvalSite fs E (evalEntry + 17771) u)
    (ended : u.regs 3 = nextPlace out rows + 48#64) (from_ : u.regs 14 = out)
    (answer : (u.regs 13).truncate 8 = if bit then 1#8 else 0#8)
    (named : op = 0x87 ∨ op = 0x88) (opcode : readLE u.mem (E.sp + 180#64) 4 = word op)
    (next : Compared p H lib post S base start fs E mine k n op bit (stackItems rows)) :
    Served p lib post u := by
  have room' := fixed.frame.room fixed.ses (by decide)
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  have writeVec : UserSpan p.writable E.vec 24 :=
    span_part fixed.ses.write fixed.inside (by decide : 24 < 2 ^ 47)
  have some : rows.length < cap := by
    have := h.stack.fits
    simp at this
    omega
  have up : nextPlace out (rows ++ [second]) = nextPlace out rows + 24#64 := by
    rw [nextPlace, nextPlace, BitVec.add_assoc, List.length_append, List.length_singleton]
    exact congrArg (out + ·) (Counts.add (24 * rows.length) 24).symm
  have pushed (v : State) (site : EvalSite fs E (evalEntry + 17872) v)
      (at_ : v.regs 3 = nextPlace out rows) (r13 : v.regs 13 = u.regs 13)
      (code : readLE v.mem (E.sp + 180#64) 4 = word op)
      (stage : Stage H S base start E mine (k + 1) v.mem n old room last out cap rows []) :
      Served p lib post v :=
    equalAnswered (bit := bit) answers fixed stage some site at_ (r13 ▸ answer) code
      fun z ptr siteZ keptZ codeZ stageZ => equalFinish fixed stageZ rfl siteZ
        (keptZ ▸ r13 ▸ answer) named codeZ next
  have removed (v : State) (site : EvalSite fs E (evalEntry + 17823) v)
      (at_ : v.regs 0 = nextPlace out rows + 24#64) (from_ : v.regs 14 = out)
      (r13 : v.regs 13 = u.regs 13) (code : readLE v.mem (E.sp + 180#64) 4 = word op)
      (stage : Stage H S base start E mine (k + 1) v.mem n old room last out cap
        (rows ++ [second]) []) : Served p lib post v := by
    have linked := fixed.linked.work fixed.ses stage.work
    have vecAt : readLE v.mem (E.sp + 160#64) 8 = E.vec :=
      stage.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
    obtain ⟨header, -, few, source, -, -⟩ := stage.top fixed
    refine stage.popped (os := []) (g := put (put v.regs 14 E.vec) 3 (nextPlace out rows))
      (back := evalEntry + 17868) (Q := fun t => t.pc = evalEntry + 17872 ∧ t.fsBase = fs ∧
        t.regs 4 = E.sp ∧ t.regs 5 = v.regs 5 ∧ t.regs 12 = v.regs 12 ∧ t.regs 13 = v.regs 13 ∧
        t.regs 3 = nextPlace out rows) fixed site.direction (by decide) (by simp) (by simp)
      ?_ ?_ ?_
    · obtain ⟨pc, r, f, m, fsV⟩ := v
      obtain ⟨pcE, top, frame, script, tls, df⟩ := site
      dsimp only at *
      subst pcE tls
      exact equalSecond linked room' top frame vecAt writeVec at_ from_ rfl few source
        (stage.topVec fixed) header.first header.stop
    · intro t dfT done codeT stageT
      obtain ⟨pcT, tlsT, topT, frameT, scriptT, r13T, r3⟩ := done
      exact pushed t ⟨pcT, topT, frameT.trans site.frame, scriptT.trans site.script, tlsT, dfT⟩ r3
        (r13T.trans r13) ((codeT 180#64 4 (by decide)).trans code) stageT
    · intro z siteZ codeZ stageZ
      have linkedZ := fixed.linked.work fixed.ses stageZ.work
      have lastZ := stageZ.stack.last
      have keptZ := siteZ.kept
      rw [calleeSaved_all] at keptZ
      simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at keptZ
      obtain ⟨pc, r, f, m, fsV⟩ := z
      obtain ⟨pcE, top, -, tls, df⟩ := siteZ
      dsimp only at *
      subst pcE tls
      obtain ⟨-, t, path, pcT, tlsT, regs, r3, same⟩ := equalRemoved (f := f) (fs := fsV) linkedZ
        keptZ.2.2.2.2.1 readVec lastZ
      exact .code path (pushed t ⟨pcT, (regs 4 (by decide)).trans top,
        (regs 5 (by decide)).trans (keptZ.2.1.trans site.frame),
        (regs 12 (by decide)).trans (keptZ.2.2.1.trans site.script), tlsT,
        path.direction.trans df⟩ r3 ((regs 13 (by decide)).trans (keptZ.2.2.2.1.trans r13))
        (same.symm ▸ (codeZ 180#64 4 (by decide)).trans code) (same.symm ▸ stageZ))
  have linked := fixed.linked.work fixed.ses h.work
  have vecAt : readLE u.mem (E.sp + 160#64) 8 = E.vec :=
    h.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
  obtain ⟨header, -, few, source, -, -⟩ := h.top fixed
  refine h.popped (os := []) (g := put u.regs 15 E.vec) (back := evalEntry + 17816)
    (Q := fun t => t.pc = evalEntry + 17823 ∧ t.fsBase = fs ∧ t.regs 4 = E.sp ∧
      t.regs 5 = u.regs 5 ∧ t.regs 12 = u.regs 12 ∧ t.regs 13 = u.regs 13 ∧
      t.regs 0 = nextPlace out (rows ++ [second]) ∧ t.regs 14 = out) fixed site.direction
    (by decide) (by simp) (by simp) ?_ ?_ ?_
  · obtain ⟨pc, r, f, m, fsV⟩ := u
    obtain ⟨pcE, top, frame, script, tls, df⟩ := site
    dsimp only at *
    subst pcE tls
    exact equalFirst linked room' top frame vecAt writeVec
      (ended.trans (by rw [up, BitVec.add_assoc]; rfl)) from_ rfl few source (h.topVec fixed)
      header.first header.stop
  · intro t dfT done codeT stageT
    obtain ⟨pcT, tlsT, topT, frameT, scriptT, r13T, r0, r14⟩ := done
    exact removed t ⟨pcT, topT, frameT.trans site.frame, scriptT.trans site.script, tlsT, dfT⟩
      (r0.trans up) r14 r13T ((codeT 180#64 4 (by decide)).trans opcode) stageT
  · intro z siteZ codeZ stageZ
    have linkedZ := fixed.linked.work fixed.ses stageZ.work
    have firstZ := stageZ.stack.first
    have lastZ := stageZ.stack.last
    have keptZ := siteZ.kept
    rw [calleeSaved_all] at keptZ
    simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at keptZ
    obtain ⟨pc, r, f, m, fsV⟩ := z
    obtain ⟨pcE, top, -, tls, df⟩ := siteZ
    dsimp only at *
    subst pcE tls
    obtain ⟨-, t, path, pcT, tlsT, regs, r0, r14, same⟩ := equalBetween (f := f) (fs := fsV)
      linkedZ keptZ.2.2.2.2.2 readVec firstZ lastZ
    exact .code path (removed t ⟨pcT, (regs 4 (by decide) (by decide)).trans top,
      (regs 5 (by decide) (by decide)).trans (keptZ.2.1.trans site.frame),
      (regs 12 (by decide) (by decide)).trans (keptZ.2.2.1.trans site.script), tlsT,
      path.direction.trans df⟩ (r0.trans up) r14
      ((regs 13 (by decide) (by decide)).trans keptZ.2.2.2.1)
      (same.symm ▸ (codeZ 180#64 4 (by decide)).trans opcode)
      (same.symm ▸ stageZ))

/-- The EQUAL handler from its first instruction to the end of the opcode. -/
theorem equalOpcode (compare : lib.Covers (compareLibrary p)) (answers : Answers p H S base)
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine (k + 1) u.mem n old room last out cap
      (rows ++ [second] ++ [row]) [])
    (site : EvalSite fs E (evalEntry + 3342) u) (one : u.regs 13 = 1)
    (named : op = 0x87 ∨ op = 0x88) (opcode : readLE u.mem (E.sp + 180#64) 4 = word op)
    (next : Compared p H lib post S base start fs E mine k n op
      (decide (second.bytes = row.bytes)) (stackItems rows)) : Served p lib post u := by
  have room' := fixed.frame.room fixed.ses (by decide)
  have linked := fixed.linked.work fixed.ses h.work
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  have vecAt : readLE u.mem (E.sp + 160#64) 8 = E.vec :=
    h.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
  have up : nextPlace out (rows ++ [second]) = nextPlace out rows + 24#64 := by
    rw [nextPlace, nextPlace, BitVec.add_assoc, List.length_append, List.length_singleton]
    exact congrArg (out + ·) (Counts.add (24 * rows.length) 24).symm
  obtain ⟨header, end_, few, source, -, short⟩ := h.top fixed
  rw [up] at header end_ source
  rw [List.length_append, List.length_singleton] at few
  have header' := h.stack.rows rows.length (by simp)
  have source' := h.header fixed (i := rows.length) (by simp)
  simp only [List.append_assoc, List.singleton_append, List.getElem_append_right le_rfl,
    Nat.sub_self, List.getElem_cons_zero] at header'
  have short' := h.short second (by simp)
  have last8 := header.last
  rw [BitVec.add_assoc] at last8
  have shape := h.span fixed (row := second) (by simp)
  have shape' := h.span fixed (row := row) (by simp)
  have sizes (x : StackRow) (lt : x.bytes.length ≤ 520) :
      (word x.bytes.length).toNat = x.bytes.length := Counts.value (by omega)
  have site' := site
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, w, path, rest⟩ := equalEnter (f := f) (fs := fsV) linked room' top frame one vecAt
    readVec h.stack.first (end_.trans (by rw [BitVec.add_assoc]; rfl)) (head := nextPlace out rows)
    rfl (by omega) source' source header'.first header'.last header.first last8 short' short
  have dfW := path.direction.trans df
  refine .code path ?_
  by_cases ask : second.bytes.length = row.bytes.length ∧ second.bytes.length ≠ 0
  · rw [ite_eq_left ask] at rest
    obtain ⟨call, r7, r6, r2⟩ := rest
    have link := link_changes call
    have stage := h.changes fixed link (by decide) (by decide)
    have ready : (compareLibrary p).ready w := by
      refine ⟨call.pc, Calling.enter call fixed dfW (by decide), ?_, ?_, ?_, ?_⟩ <;>
        simp only [r7, r6, r2, sizes second short']
      · exact shape.1
      · exact ask.1 ▸ shape'.1
      · exact Calling.belowBlock call fixed shape.2
      · exact ask.1 ▸ Calling.belowBlock call fixed shape'.2
    refine .cover compare ready fun v reply => ?_
    obtain ⟨back, keep, response⟩ := reply
    have siteV := call.returned back
    rw [Calling.lowest call] at keep
    have keep' : Changes (StackBlock.spots E.sp [(18446744073709547512#64, 4096)]) w.mem v.mem :=
      keep
    have stageV := stage.changes fixed keep' (by decide) (by decide)
    have rowsW := stage.stack.rows
    have d1 := (rowsW rows.length (by simp)).data
    have d2 := (stage.top fixed).1.data
    simp only [List.append_assoc, List.singleton_append, List.getElem_append_right le_rfl,
      Nat.sub_self, List.getElem_cons_zero] at d1
    have same : (v.regs 0).truncate 32 = 0#32 ↔ second.bytes = row.bytes := by
      have := Core.Memcmp.Result.zero response
      rw [r7, r6, r2] at this
      refine this.trans ?_
      change ShaReply.argument _ _ _ = ShaReply.argument _ _ _ ↔ _
      rw [d1, ask.1, d2]
    have codeV : readLE v.mem (E.sp + 180#64) 4 = word op := by
      refine (keep.read (Clear.apart (r := (E.sp + 180#64, 4))
        (List.forall_mem_singleton.mpr below_opcode))).trans ?_
      exact (link.read (Clear.apart (r := (E.sp + 180#64, 4)) link_opcode)).trans opcode
    have linkedV := fixed.linked.work fixed.ses stageV.work
    have keptV := siteV.kept
    rw [calleeSaved_all] at keptV
    simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at keptV
    obtain ⟨pcV, rV, fV, mV, fsW⟩ := v
    obtain ⟨pcE, topV, -, tlsV, dfV⟩ := siteV
    dsimp only at *
    subst pcE tlsV
    obtain ⟨-, z, pathZ, pcZ, tlsZ, regs, r13, sameZ⟩ := equalAnswer (r := rV) (f := fV)
      (fs := fsW) linkedV
    refine .code pathZ (equalRemove answers fixed (sameZ.symm ▸ stageV)
      ⟨pcZ, (regs 4 (by decide)).trans topV, (regs 5 (by decide)).trans (keptV.2.1.trans frame),
        (regs 12 (by decide)).trans (keptV.2.2.1.trans script), tlsZ, pathZ.direction.trans dfV⟩
      ((regs 3 (by decide)).trans keptV.1) ((regs 14 (by decide)).trans keptV.2.2.2.2.1) ?_ named
      (sameZ.symm ▸ codeV) next)
    rw [r13]
    simp only [same, decide_eq_true_eq]
  · rw [ite_eq_right ask] at rest
    obtain ⟨pcW, tlsW, topW, frameW, scriptW, r3, r14, r13, same⟩ := rest
    refine equalRemove answers fixed (same.symm ▸ h) ⟨pcW, topW, frameW.trans frame,
      scriptW.trans script, tlsW, dfW⟩ r3 r14 ?_ named (same.symm ▸ opcode) next
    rw [r13]
    by_cases eq : second.bytes.length = row.bytes.length
    · have zero : second.bytes.length = 0 := by
        by_contra some
        exact ask ⟨eq, some⟩
      have both : second.bytes = row.bytes := by
        rw [List.length_eq_zero_iff.mp zero, List.length_eq_zero_iff.mp (eq.symm.trans zero)]
      simp [both]
    · have other : second.bytes ≠ row.bytes := fun same => eq (congrArg _ same)
      simp [eq, other]

end BtcLean.Impl.ISA.X86.Interpreter
