import BtcLean.Impl.ISA.X86.InterpreterHelperCall
import BtcLean.Impl.ISA.X86.InterpreterUnary
import BtcLean.Impl.ISA.X86.InterpreterWithinCode
import BtcLean.Impl.ISA.X86.InterpreterWithinPopCode
import BtcLean.Impl.ISA.X86.InterpreterWithinPush

/-!
  # OP_WITHIN on x86-64

  Checked claims:
  * `withinRuns`: OP_WITHIN pushes whether a value is at least the lower
    bound and below the upper bound. It fails with the status 17 if an
    operand is missing.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (ExecState Opcode ScriptNum.read)
open BtcLean.Script.Interpreter (encodeBool within)
open BtcLean.Secp256k1 (Point)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs old out : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k n room cap : Nat} {last : List UInt8} {u : State} {post : State → Prop}
  {front : List StackRow} {value lower upper : StackRow} {x low high : Int}

/-- A stack has at most two elements or three known ones at the top. -/
private theorem three_rows (rows : List StackRow) : rows.length ≤ 2 ∨
    ∃ front value lower upper, rows = front ++ [value] ++ [lower] ++ [upper] := by
  rcases two_rows rows with few | ⟨front, lower, upper, rfl⟩
  · exact .inl (by omega)
  rcases List.eq_nil_or_concat' front with rfl | ⟨front, value, rfl⟩
  · exact .inl (by simp)
  · exact .inr ⟨front, value, lower, upper, rfl⟩

/-- A slot keeps its value while another slot of the frame changes. -/
private theorem slot_kept {o z : Word × Nat} {m heap : Memory}
    (keep : Changes (StackBlock.spots E.sp [z]) m heap) (far : SlotsApart z o) :
    readLE heap (E.sp + o.1) o.2 = readLE m (E.sp + o.1) o.2 :=
  keep.read (Clear.apart (r := (E.sp + o.1, o.2)) (List.forall_mem_singleton.mpr far.spots))

/-- The three operands are read into slots of the frame. -/
private theorem withinRead {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
    (services : Services p H lib S base encode pair) (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k u.mem n old room last out cap
      (front ++ [value] ++ [lower] ++ [upper]) [])
    (site : EvalSite fs E (evalEntry + 6197) u) (few : front.length ≤ 1097)
    (readX : ScriptNum.read false 4 value.bytes = some x)
    (readL : ScriptNum.read false 4 lower.bytes = some low)
    (readH : ScriptNum.read false 4 upper.bytes = some high)
    (next : ∀ w, EvalSite fs E (evalEntry + 14361) w →
      readLE w.mem (E.sp + 240#64) 8 = BitVec.ofInt 64 x →
      readLE w.mem (E.sp + 248#64) 8 = BitVec.ofInt 64 low →
      readLE w.mem (E.sp + 256#64) 8 = BitVec.ofInt 64 high →
      Stage H S base start E mine k w.mem n old room last out cap
        (front ++ [value] ++ [lower] ++ [upper]) [] → Served p lib post w) :
    Served p lib post u := by
  have room' := fixed.frame.room fixed.ses (by decide)
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  have vecCell {heap : Memory} {rows' : List StackRow}
      (stage : Stage H S base start E mine k heap n old room last out cap rows' []) :
      readLE heap (E.sp + 160#64) 8 = E.vec :=
    stage.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
  have size : (front ++ [value] ++ [lower] ++ [upper]).length = front.length + 3 := by simp
  -- the value
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, heap, g, keep, call, to_, from_, two, one, g3, g5, g12⟩ := withinEnter
    (f := f) (fs := fsV) (fixed.linked.work fixed.ses h.work) room' top frame (vecCell h) readVec
    h.stack.first (size ▸ h.stack.last) (by omega)
    (h.cells (67#64, 1, 0) (by simp [EvalCall.cells]))
  have h := h.changes fixed keep (by decide) (by decide)
  have h := h.changes fixed (link_changes call) (by decide) (by decide)
  refine .code path (h.numberCall services.helpers fixed call (path.direction.trans df)
    (by decide) (o := 240#64) (i := front.length) (limit := 4) (v := x) (by decide) (by decide)
    to_ (by simp) from_ two one (by decide) (by simpa using readX) fun w site slotX _ h => ?_)
  clear call keep path to_ from_ two one top frame df
  -- the lower bound
  have regs := calleeSaved_all.mp site.kept
  replace script := regs.2.2.1.trans (g12.trans script)
  replace g3 := regs.1.trans g3
  replace g5 := regs.2.1.trans g5
  clear regs g12
  obtain ⟨pc, r, f, m, fsW⟩ := w
  obtain ⟨pcE, top, -, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, heap, g, keep, call, to_, from_, two, one, g3', g5', g12⟩ := withinSecond
    (f := f) (fs := fsW) (count := front.length) (fixed.linked.work fixed.ses h.work) room'
    top g5 g3 (vecCell h) readVec h.stack.first (size ▸ h.stack.last) (by omega)
  replace slotX := (slot_kept (o := (240#64, 8)) keep (by decide)).trans slotX
  replace slotX := (slot_kept (o := (240#64, 8)) (link_changes call) (by decide)).trans slotX
  have h := h.changes fixed keep (by decide) (by decide)
  have h := h.changes fixed (link_changes call) (by decide) (by decide)
  refine .code path (h.numberCall services.helpers fixed call (path.direction.trans df)
    (by decide) (o := 248#64) (i := front.length + 1) (limit := 4) (v := low) (by decide)
    (by decide) to_ (by simp) from_ two one (by decide) (by simpa using readL)
    fun w site slotL quiet h => ?_)
  replace slotX := (quiet 240#64 8 (by decide) (by decide)).trans slotX
  clear quiet call keep path to_ from_ two one top df
  -- the upper bound
  have regs := calleeSaved_all.mp site.kept
  replace script := regs.2.2.1.trans (g12.trans script)
  replace g3 := regs.1.trans g3'
  replace g5 := regs.2.1.trans g5'
  clear regs g12
  obtain ⟨pc, r, f, m, fsW⟩ := w
  obtain ⟨pcE, top, -, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, heap, g, keep, call, to_, from_, two, one, g5', g12⟩ := withinThird
    (f := f) (fs := fsW) (count := front.length) (fixed.linked.work fixed.ses h.work) room'
    top g5 g3 (vecCell h) readVec h.stack.first (size ▸ h.stack.last) (by omega)
  replace slotX := (slot_kept (o := (240#64, 8)) keep (by decide)).trans slotX
  replace slotX := (slot_kept (o := (240#64, 8)) (link_changes call) (by decide)).trans slotX
  replace slotL := (slot_kept (o := (248#64, 8)) keep (by decide)).trans slotL
  replace slotL := (slot_kept (o := (248#64, 8)) (link_changes call) (by decide)).trans slotL
  have h := h.changes fixed keep (by decide) (by decide)
  have h := h.changes fixed (link_changes call) (by decide) (by decide)
  refine .code path (h.numberCall services.helpers fixed call (path.direction.trans df)
    (by decide) (o := 256#64) (i := front.length + 2) (limit := 4) (v := high) (by decide)
    (by decide) to_ (by simp) from_ two one (by decide) (by simpa using readH)
    fun w site slotH quiet h => ?_)
  exact next w (EvalSite.back site g5' (g12.trans script))
    ((quiet 240#64 8 (by decide) (by decide)).trans slotX)
    ((quiet 248#64 8 (by decide) (by decide)).trans slotL) slotH h

/-- The end of the stack is one header above the new top. -/
private theorem place_after (rows : List StackRow) (row : StackRow) :
    nextPlace out (rows ++ [row]) = nextPlace out rows + 24#64 := by
  rw [nextPlace, nextPlace, BitVec.add_assoc, List.length_append, List.length_singleton]
  exact congrArg (out + ·) (Counts.add (24 * rows.length) 24).symm

/-- The comparison, the three removals and the push. -/
private theorem withinPushed (answers : Answers p H S base)
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine (k + 1) u.mem n old room last out cap
      (front ++ [value] ++ [lower] ++ [upper]) [])
    (site : EvalSite fs E (evalEntry + 14361) u) (few : front.length ≤ 1097)
    (slotX : readLE u.mem (E.sp + 240#64) 8 = BitVec.ofInt 64 x)
    (slotL : readLE u.mem (E.sp + 248#64) 8 = BitVec.ofInt 64 low)
    (slotH : readLE u.mem (E.sp + 256#64) 8 = BitVec.ofInt 64 high)
    (smallX : x.natAbs < 2 ^ 31) (smallL : low.natAbs < 2 ^ 31) (smallH : high.natAbs < 2 ^ 31)
    (next : ∀ t ptr, EvalSite fs E (evalEntry + 684) t → t.regs 13 = E.altLast →
      t.regs 15 = E.altFirst → t.regs 2 = word (front.length + 1) →
      Stage H S base start E mine k t.mem n old room last out cap
        (front ++ [⟨ptr, answerSize (decide (low ≤ x ∧ x < high)),
          encodeBool (decide (low ≤ x ∧ x < high))⟩]) [] → Served p lib post t) :
    Served p lib post u := by
  have room' := fixed.frame.room fixed.ses (by decide)
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  have writeVec : UserSpan p.writable E.vec 24 :=
    span_part fixed.ses.write fixed.inside (by decide : 24 < 2 ^ 47)
  have vecCell {heap : Memory} {rows' : List StackRow}
      (stage : Stage H S base start E mine (k + 1) heap n old room last out cap rows' []) :
      readLE heap (E.sp + 160#64) 8 = E.vec :=
    stage.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
  have fits := h.stack.fits
  simp only [List.length_append, List.length_singleton] at fits
  -- the comparison
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, pcT, tlsT, topT, frameT, scriptT, answer, same⟩ := withinCompare (f := f)
    (fs := fsV) (fixed.linked.work fixed.ses h.work) room' top frame slotX slotL slotH smallX
    smallL smallH
  replace df := path.direction.trans df
  replace script := scriptT.trans script
  refine .code path ?_
  clear path top frame slotX slotL slotH
  -- the upper bound is removed
  obtain ⟨header, last_, fewer, source, -, -⟩ := h.top fixed
  obtain ⟨pc, r, f, m, fsT⟩ := t
  dsimp only at *
  subst pcT tlsT same
  refine h.removed fixed df (withinPopHigh (f := f) (fs := fsT) (fixed.linked.work fixed.ses h.work)
    room' topT frameT (vecCell h) readVec writeVec h.stack.first last_ rfl fewer source
    (h.topVec fixed) header.first header.stop) fun v dfV there _ h => ?_
  obtain ⟨⟨pcV, tlsV, topV, frameV, scriptV⟩, r13, r2, r1⟩ := there
  replace script := scriptV.trans script
  replace answer := (congrArg (BitVec.truncate 8) r13).trans answer
  clear topT frameT scriptV last_ fewer source header r13
  -- the lower bound is removed
  obtain ⟨header, -, fewer, source, -, -⟩ := h.top fixed
  obtain ⟨pc, r, f, m, fsT⟩ := v
  dsimp only at *
  subst pcV tlsV
  refine h.removed fixed dfV (withinPopLow (f := f) (fs := fsT) (fixed.linked.work fixed.ses h.work)
    room' topV frameV (vecCell h) readVec writeVec r1 (r2.trans (place_after _ _)) rfl fewer source
    (h.topVec fixed) header.first header.stop) fun v dfW there _ h => ?_
  obtain ⟨⟨pcV, tlsV, topW, frameW, scriptV⟩, r13, r0, r1⟩ := there
  replace script := scriptV.trans script
  replace answer := (congrArg (BitVec.truncate 8) r13).trans answer
  clear topV frameV scriptV fewer source header r13
  -- the value is removed
  obtain ⟨header, -, fewer, source, -, -⟩ := h.top fixed
  obtain ⟨pc, r, f, m, fsT⟩ := v
  dsimp only at *
  subst pcV tlsV
  refine h.removed fixed dfW (withinPopValue (f := f) (fs := fsT)
    (fixed.linked.work fixed.ses h.work) room' topW frameW (vecCell h) readVec writeVec r1
    (r0.trans (place_after _ _)) rfl fewer source (h.topVec fixed) header.first header.stop)
    fun v dfX there _ h => ?_
  obtain ⟨⟨pcV, tlsV, topX, frameX, scriptV⟩, r13, r3⟩ := there
  -- the push
  exact withinAnswered answers (tlsV ▸ fixed) h (by omega) (by omega)
    ⟨pcV, topX, frameX, scriptV.trans script, rfl, dfX⟩ r3
    ((congrArg (BitVec.truncate 8) r13).trans answer) (tlsV ▸ next)

/-- The handler of the opcode. -/
private theorem withinPlace : handlerPlace (0xa5 : UInt8).toNat = 6197 := by decide

/-- OP_WITHIN. -/
theorem withinRuns : StackRuns 1 0xa5 := by
  intro p H lib S base start fs E table tx cache ctx c encode pair mine k old room data out cap
    rows next s u post around at_ numbers done
  have fixed := around.fixed
  have h := at_.stage
  have site := at_.site
  rw [target, withinPlace] at site
  have few := at_.few
  have meaning : Script.Interpreter.execute c data next (Opcode.ofByte 0xa5) s = within s := rfl
  rw [meaning] at done numbers
  unfold within at numbers done
  rcases three_rows rows with one | ⟨front, value, lower, upper, rfl⟩
  · obtain ⟨pc, r, f, m, fsV⟩ := u
    obtain ⟨pcE, top, frame, script, tls, df⟩ := site
    dsimp only at *
    subst pcE tls
    obtain ⟨-, t, path, heap, keep, failed⟩ := withinShort (f := f) (fs := fsV)
      (fixed.linked.work fixed.ses h.work) (fixed.frame.room fixed.ses (by decide)) top frame
      (h.cells (160#64, 8, E.vec) (by simp [EvalCall.cells]))
      (span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)) h.stack.first h.stack.last
      one (h.cells (152#64, 8, E.err) (by simp [EvalCall.cells]))
      (h.cells (320#64, 8, E.altFirst) (by simp [EvalCall.cells]))
      (h.cells (328#64, 8, E.altLast) (by simp [EvalCall.cells])) fixed.errSome (err_write fixed)
    replace done : Failing p H lib post S base start fsV E mine k 17 := by
      rw [← at_.items] at done
      match rows, one with
      | [], _ => exact done
      | [_], _ => exact done
      | [_, _], _ => exact done
    exact .code path (Failing.next (j := 1) done fixed (h.changes fixed keep (by decide)
      (by decide)) (script ▸ failed) (path.direction.trans df) (by decide))
  have items : s.stack = upper.bytes :: lower.bytes :: value.bytes :: stackItems front := by
    rw [← at_.items, stackItems_snoc, stackItems_snoc, stackItems_snoc]
  rw [items] at numbers done
  obtain ⟨x, readX, okX, smallX⟩ := read_operand (bytes := value.bytes)
    (fun bad => numbers (by simp only [bad]; rfl))
  simp only [okX] at numbers done
  obtain ⟨low, readL, okL, smallL⟩ := read_operand (bytes := lower.bytes)
    (fun bad => numbers (by simp only [bad]; rfl))
  simp only [okL] at numbers done
  obtain ⟨high, readH, okH, smallH⟩ := read_operand (bytes := upper.bytes)
    (fun bad => numbers (by simp only [bad]; rfl))
  simp only [okH] at done
  replace done : Checking p H lib post S base start fs E mine k s.opCount
      (encodeBool (decide (low ≤ x ∧ x < high)) :: stackItems front) := done
  simp only [List.length_append, List.length_singleton] at few
  refine withinRead around.services fixed h site (by omega) readX readL readH
    fun w siteW slotX slotL slotH stageW => ?_
  exact withinPushed around.services.answers fixed stageW siteW (by omega) slotX slotL slotH smallX
    smallL smallH fun t ptr siteT r13 r15 r2 stageT => done t old room data out cap
      (front ++ [⟨ptr, answerSize (decide (low ≤ x ∧ x < high)),
        encodeBool (decide (low ≤ x ∧ x < high))⟩]) siteT r13 r15
      (r2.trans (congrArg word (by simp))) (by rw [stackItems_snoc]) stageT

end BtcLean.Impl.ISA.X86.Interpreter
