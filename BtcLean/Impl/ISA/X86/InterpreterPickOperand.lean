import BtcLean.Impl.ISA.X86.InterpreterPickFindCode
import BtcLean.Impl.ISA.X86.InterpreterPickPushCode
import BtcLean.Impl.ISA.X86.InterpreterPickSaveCode
import BtcLean.Impl.ISA.X86.InterpreterUnary

/-!
  # The common part of OP_PICK and OP_ROLL on x86-64

  Both opcodes read and check the number in the same way. At the end both
  push the copy in the frame and release it.

  Checked claims:
  * `StackGrows.pickOrRoll`: the handler fails like the reference. Otherwise
    the code of the copy starts with the header of the right element.
  * `pickPushed`: the end of the handler pushes the copy.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (Opcode)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs old out : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {i j k n room cap pc exit : Nat} {last : List UInt8} {rows front tail : List StackRow}
  {row : StackRow} {u : State} {post : State → Prop} {x : Word} {op : UInt8} {roll : Bool}

/-- The exit for a missing operand ends the call with the status 17. -/
theorem ShortExit.fails (leave : ShortExit exit) (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine (k + j) u.mem n old room last out cap rows [])
    (site : EvalSite fs E (evalEntry + BitVec.ofNat 64 exit) u)
    (done : Failing p H lib post S base start fs E mine k 17) : Served p lib post u := by
  have body := h.body fixed
  have ends := h.exits fixed
  obtain ⟨pcU, r, f, m, fsU⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, failed⟩ := leave (f := f) (fs := fsU) body.linked body.room top frame ends
  exact .code path (Failing.next done fixed h (script ▸ failed) (path.direction.trans df)
    (by decide))

/-- One element in the middle of the stack. -/
theorem split_rows (lt : i < rows.length) : ∃ front row tail, rows = front ++ row :: tail ∧
    tail.length = i := by
  refine ⟨rows.take (rows.length - (i + 1)), rows[rows.length - (i + 1)],
    rows.drop (rows.length - (i + 1) + 1), by simp, ?_⟩
  rw [List.length_drop]
  omega

/-- The elements of the reference around one element. -/
theorem stackItems_split : stackItems (front ++ row :: tail) =
    stackItems tail ++ row.bytes :: stackItems front := by
  simp [stackItems]

/-- The element below `tail` in the reference, and the stack without it. -/
theorem stackItems_pick : (stackItems (front ++ row :: tail))[tail.length]? = some row.bytes ∧
    (stackItems (front ++ row :: tail)).eraseIdx tail.length = stackItems (front ++ tail) := by
  have size : (stackItems tail).length = tail.length := stackItems_length
  rw [stackItems_split]
  refine ⟨?_, ?_⟩
  · rw [List.getElem?_append_right (by omega), size, Nat.sub_self, List.getElem?_cons_zero]
  · rw [List.eraseIdx_append_of_length_le (by omega), size, Nat.sub_self, List.eraseIdx_cons_zero]
    simp [stackItems]

/-- The common part of both opcodes. -/
theorem StackGrows.pickOrRoll (place : target op = evalEntry + BitVec.ofNat 64 3098)
    (same : ∀ c data next s, Script.Interpreter.execute c data next (Opcode.ofByte op) s =
      Script.Interpreter.pickOrRoll roll s)
    (main : ∀ {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
      {base start : Memory} {fs : Word} {E : EvalCall} {mine : List (Word × Nat)} {k n : Nat}
      {old : Word} {room : Nat} {last : List UInt8} {out : Word} {cap : Nat}
      {front tail : List StackRow} {row : StackRow} {u : State} {post : State → Prop},
      EvalFixed p H lib S base start fs E →
      Loaded H S base start E mine (k + (2 + share (front ++ row :: tail).length) + 1) u.mem n old
        room last out cap (front ++ row :: tail) [] [] →
      EvalSite fs E (evalEntry + BitVec.ofNat 64 12951) u →
      pickReady (word tail.length) (out + word (24 * front.length)) u.regs →
      readLE u.mem (E.sp + 180#64) 4 = word op.toNat → front.length + (tail.length + 1) ≤ 4000000 →
      Checking p H lib post S base start fs E mine k n
        (row.bytes :: stackItems (front ++ if roll then tail else row :: tail)) →
      Served p lib post u) :
    StackGrows 3 op := by
  intro p H lib S base start fs E table tx cache ctx c encode pair mine k old room data out cap
    rows next s u post around at_ numbers done
  have fixed := around.fixed
  have h := at_.stage
  have few := at_.few
  have site := at_.site
  have opcode := at_.opcode
  rw [place] at site
  rw [same] at done numbers
  unfold Script.Interpreter.pickOrRoll at done numbers
  rw [← at_.items] at done numbers
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  have writeVec : UserSpan p.writable E.vec 24 :=
    span_part fixed.ses.write fixed.inside (by decide : 24 < 2 ^ 47)
  have room' := fixed.frame.room fixed.ses (by decide)
  rcases List.eq_nil_or_concat' rows with rfl | ⟨rest, operand, rfl⟩
  · exact pickFew.fails pickExit fixed h site (by simp) done
  rcases List.eq_nil_or_concat' rest with rfl | ⟨rest', under, rfl⟩
  · exact pickFew.fails pickExit fixed h site (by simp) done
  have size : (rest' ++ [under] ++ [operand]).length = rest'.length + 2 := by simp
  have items : stackItems (rest' ++ [under] ++ [operand]) =
      operand.bytes :: under.bytes :: stackItems rest' := by simp [stackItems]
  have items' : under.bytes :: stackItems rest' = stackItems (rest' ++ [under]) := by
    simp [stackItems]
  rw [size] at few
  rw [items] at done numbers
  obtain ⟨v, read, ok, small⟩ := read_operand (bytes := operand.bytes)
    (fun bad => numbers (by simp only [bad]; rfl))
  simp only [ok, bind, Except.bind] at done
  rw [items'] at done
  -- the call that reads the number
  have body := h.body fixed
  rw [size] at body
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, heap, keep, call, to_, from_, two, one⟩ := pickEnter (f := f) (fs := fsU)
    body top frame (h.cells (67#64, 1, 0) (by simp [EvalCall.cells]))
  have h1 := (h.changes fixed keep (by decide) (by decide)).changes fixed (link_changes call)
    (by decide) (by decide)
  have op1 := (((link_changes call).read (Clear.apart (r := (E.sp + 180#64, 4)) link_opcode)).trans
    (keep.read (Clear.apart (r := (E.sp + 180#64, 4)) (List.forall_mem_singleton.mpr
      (show SlotsApart (56#64, 8) (180#64, 4) by decide).spots)))).trans opcode
  refine .code path (h1.numberCall around.services.helpers fixed call (path.direction.trans df)
    (by decide) (o := 208#64) (i := rest'.length + 1) (limit := 4) (v := v) (by decide)
    (by decide) to_ (by simp) from_ two one (by decide) (by simpa using read)
    fun w site slot quiet h2 => ?_)
  have op2 := (quiet 180#64 4 (by decide) (by decide)).trans op1
  have regs := calleeSaved_all.mp site.kept
  -- the operand leaves the stack
  obtain ⟨header, end_, fewer, source, -, -⟩ := h2.top fixed
  obtain ⟨pc, q, f, m2, fsW⟩ := w
  obtain ⟨pcE, topW, keptW, tls, dfW⟩ := site
  dsimp only at *
  subst pcE tls
  refine h2.removed fixed dfW (pickPop (f := f) (fs := fsW) (v := v)
    (fixed.linked.work fixed.ses h2.work) room' topW (regs.2.1.trans frame)
    (h2.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])) readVec writeVec
    h2.stack.first end_ rfl fewer source (h2.topVec fixed) header.first header.stop slot small)
    fun x dfX there quiet h3 => ?_
  have op3 := (quiet 180#64 4 (by decide)).trans op2
  obtain ⟨pcX, tlsX, topX, frameX, scriptX, index⟩ := there
  replace scriptX := scriptX.trans (regs.2.2.1.trans script)
  have body := h3.body fixed
  have count : (rest' ++ [under]).length = rest'.length + 1 := by simp
  obtain ⟨pc, q', f, m3, fsX⟩ := x
  dsimp only at *
  subst pcX tlsX
  rw [count] at body
  by_cases bad : v < 0 ∨ (rest'.length : Int) < v
  · obtain ⟨-, y, pathY, pcY, topY, frameY, scriptY, tlsY, keepY⟩ := pickBad (f := f) (fs := fsX)
      body frameX index small bad
    refine .code pathY (pickRangeExit.fails (j := _) fixed
      (h3.changes fixed keepY (by decide) (by decide)) ⟨pcY, topY.trans topX, frameY.trans frameX,
        scriptY.trans scriptX, tlsY, pathY.direction.trans dfX⟩ ?_)
    rcases bad with neg | big
    · simp only [neg, ↓reduceIte] at done
      exact done
    · have none : (stackItems (rest' ++ [under]))[v.toNat]? = none := by
        rw [List.getElem?_eq_none_iff, stackItems_length, count]
        omega
      simp only [show ¬v < 0 by omega, ↓reduceIte, none] at done
      exact done
  · obtain ⟨pos, le⟩ := not_or.mp bad
    obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.not_lt.mp pos)
    obtain ⟨front, row, tail, split, len⟩ := split_rows (i := i) (rows := rest' ++ [under])
      (by omega)
    have total : front.length + (tail.length + 1) = rest'.length + 1 := by
      rw [← count, split]
      simp
    obtain ⟨-, y, pathY, g, heap', g5, g12, keepY, siteY, y13, y3, y16, y17⟩ := pickFind (f := f)
      (fs := fsX) body topX frameX (index.trans (pickIndex_nat (by omega))) (by omega)
    have h4 := h3.changes fixed keepY (by decide) (by decide)
    have op4 := (keepY.read (Clear.apart (r := (E.sp + 180#64, 4)) (List.forall_mem_singleton.mpr
      (show SlotsApart (56#64, 8) (180#64, 4) by decide).spots))).trans op3
    rw [← siteY.mem] at h4 op4
    rw [split] at h4 done
    refine .code pathY (main (k := k) fixed (h4.loaded.less ?_) ⟨siteY.pc, siteY.top,
      (siteY.kept 5 (by decide)).trans (g5.trans frameX),
      (siteY.kept 12 (by decide)).trans (g12.trans scriptX), siteY.tls,
      pathY.direction.trans dfX⟩ ⟨?_, by rw [len]; exact y3, y16, y17⟩ op4 (by omega) ?_)
    · have := share_mono (show (front ++ row :: tail).length ≤ (front ++ row :: tail ++
        [operand]).length by simp)
      unfold wide
      omega
    · rw [y13, show rest'.length - i = front.length by omega]
    · obtain ⟨item, rest⟩ := stackItems_pick (front := front) (row := row) (tail := tail)
      rw [len] at item rest
      simp only [show ¬(i : Int) < 0 by omega, ↓reduceIte, Int.toNat_natCast,
        item, rest] at done
      cases roll <;> exact done

/-- The end of both opcodes. -/
theorem pickPushed (fixed : EvalFixed p H lib S base start fs E)
    {t : Word} {bytes : List UInt8}
    (h : Loaded H S base start E mine (k + 1 + growth rows.length cap) u.mem n old room last out cap
      rows [⟨800#64, t, bytes⟩] []) (short : bytes.length ≤ 520) (few : rows.length ≤ 4000256)
    (site : EvalSite fs E (evalEntry + BitVec.ofNat 64 13098) u)
    (place : u.regs 13 = nextPlace out rows)
    (done : Checking p H lib post S base start fs E mine k n (bytes :: stackItems rows)) :
    Served p lib post u := by
  refine (PushSite.of pickSecond pickSecondGot pickSecondHold pickSecondBack pickSecondFinish
    pickSecondGrown (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (by decide)) fixed h
    List.mem_cons_self short few site place fun v out cap a h site r3 => ?_
  refine (FreeSite.of pickFree pickFreed (by decide)) fixed h short site r3 fun v h site => ?_
  exact done.going fixed v _ _ _ _ _ _ site (by simp [stackItems]) h.stage

end BtcLean.Impl.ISA.X86.Interpreter
