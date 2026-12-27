import BtcLean.Impl.ISA.RV64.CoreEvalUnary
import BtcLean.Impl.ISA.RV64.CoreEvalWithinPopCode
import BtcLean.Impl.ISA.RV64.CoreEvalWithinPushCode

/-!
  # OP_WITHIN on RV64

  Checked claims:
  * `withinRuns`: OP_WITHIN pushes whether a value is at least the lower
    bound and below the upper bound. It fails with the status 17 if an
    operand is missing.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open BtcLean.Script (ExecState Opcode ScriptNum.read)
open BtcLean.Script.Interpreter (encodeBool within)
open BtcLean.Secp256k1 (Point)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {cell old out : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k n room cap : Nat} {last : List UInt8} {u : State} {post : State → Prop}
  {front : List StackRow} {value lower upper : StackRow} {x low high : Int} {bit : Bool}

/-- A stack has at most two elements or three known ones at the top. -/
theorem three_rows (rows : List StackRow) : rows.length ≤ 2 ∨
    ∃ front value lower upper, rows = front ++ [value] ++ [lower] ++ [upper] := by
  rcases two_rows rows with few | ⟨front, lower, upper, rfl⟩
  · exact .inl (by omega)
  rcases List.eq_nil_or_concat' front with rfl | ⟨front, value, rfl⟩
  · exact .inl (by simp)
  · exact .inr ⟨front, value, lower, upper, rfl⟩

/-- The three operands are read into slots of the frame. -/
private theorem withinRead {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
    (services : Services p H lib S base encode pair)
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k u.mem n old room last out cap
      (front ++ [value] ++ [lower] ++ [upper]) [])
    (site : EvalSite E (evalEntry + 2978) u) (few : front.length ≤ 3999997)
    (readX : ScriptNum.read false 4 value.bytes = some x)
    (readL : ScriptNum.read false 4 lower.bytes = some low)
    (readH : ScriptNum.read false 4 upper.bytes = some high)
    (next : ∀ w, EvalSite E (evalEntry + 8346) w → w.regs 20 = third →
      readLE w.mem (E.sp + 264#64) 8 = BitVec.ofInt 64 x →
      readLE w.mem (E.sp + 272#64) 8 = BitVec.ofInt 64 low →
      readLE w.mem (E.sp + 280#64) 8 = BitVec.ofInt 64 high →
      Stage H S base start E mine k w.mem n old room last out cap
        (front ++ [value] ++ [lower] ++ [upper]) [] → Served p lib post w) :
    Served p lib post u := by
  have room' := fixed.frame.room fixed.ses
  have readVec := span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  have size : (front ++ [value] ++ [lower] ++ [upper]).length = front.length + 3 := by simp
  -- the value
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  obtain ⟨t, path, pc, link, to_, from_, minimal, largest, kept, ratio, same⟩ := withinEnter
    (fixed.linked.work fixed.ses h.work) room' hold.all.1 hold.all.2.2.2.1 readVec fixed.vecEven
    h.stack.first (size ▸ h.stack.last) (by omega) (h.cells (104#64, 8, 0)
      (by simp [EvalCall.cells])) (fixed.third.now h.work) fixed.third.read
  rw [← same] at h
  refine .code path (h.numberCall (vals := [(20, third)]) services.helpers fixed pc link
    (by decide) (by decide) (by decide) (by decide) to_ (i := front.length) (limit := 4) (v := x)
    (by simp) from_ minimal largest (by decide) (hold.keep kept) (by simpa [Regs] using ratio)
    (by decide) (by simpa using readX) fun w pc hold regs slotX _ h => ?_)
  clear to_ from_ minimal largest link path ratio kept
  -- the lower bound
  obtain ⟨pcW, r, m⟩ := w
  dsimp only at *
  subst pc
  have ratio : r 20 = third := regs (20, third) (by simp)
  obtain ⟨t, path, pc, link, to_, from_, minimal, largest, kept, same⟩ := withinSecond
    (fixed.linked.work fixed.ses h.work) room' hold.all.1 hold.all.2.2.2.1 readVec fixed.vecEven
    h.stack.first (size ▸ h.stack.last) (by omega)
    (h.cells (104#64, 8, 0) (by simp [EvalCall.cells])) ratio
  rw [← same] at h slotX
  refine .code path (h.numberCall (vals := [(20, third)]) services.helpers fixed pc link
    (by decide) (by decide) (by decide) (by decide) to_ (i := front.length + 1)
    (limit := 4) (v := low) (by simp) from_ minimal largest (by decide)
    (hold.keep fun j mem => kept j (List.mem_append_left _ mem))
    (by simpa [Regs] using (kept 20 (by decide)).trans ratio)
    (by decide) (by simpa using readL) fun w pc hold regs slotL quiet h => ?_)
  replace slotX := (quiet 264#64 8 (by decide) (by decide)).trans slotX
  clear quiet to_ from_ minimal largest link path ratio kept
  -- the upper bound
  obtain ⟨pcW, r, m⟩ := w
  dsimp only at *
  subst pc
  have ratio : r 20 = third := regs (20, third) (by simp)
  obtain ⟨-, ended, fewer, -, -, -⟩ := h.top fixed
  obtain ⟨t, path, pc, link, to_, from_, minimal, largest, kept, same⟩ := withinThird
    (fixed.linked.work fixed.ses h.work) room' hold.all.1 hold.all.2.2.2.1 readVec fixed.vecEven
    h.stack.first ended rfl fewer (h.cells (104#64, 8, 0) (by simp [EvalCall.cells]))
  rw [← same] at h slotX slotL
  refine .code path (h.numberCall (vals := [(20, third)]) services.helpers fixed pc link
    (by decide) (by decide) (by decide) (by decide) to_
    (i := (front ++ [value] ++ [lower]).length)
    (limit := 4) (v := high) (by simp) from_ minimal largest (by decide)
    (hold.keep fun j mem => kept j (List.mem_append_left _ mem))
    (by simpa [Regs] using (kept 20 (by decide)).trans ratio)
    (by decide) (by simpa using readH) fun w pc hold regs slotH quiet h => ?_)
  exact next w ⟨pc, hold⟩ (regs (20, third) (by simp))
    ((quiet 264#64 8 (by decide) (by decide)).trans slotX)
    ((quiet 272#64 8 (by decide) (by decide)).trans slotL) slotH h

/-- The end of the stack is one header above the new top. -/
private theorem place_after (rows : List StackRow) (row : StackRow) :
    nextPlace out (rows ++ [row]) = nextPlace out rows + 24#64 := by
  rw [nextPlace, nextPlace, BitVec.add_assoc, List.length_append, List.length_singleton]
  exact congrArg (out + ·) (X86.Counts.add (24 * rows.length) 24).symm

/-- The registers with the factor of the element count and the answer. -/
private abbrev factorBit (bit : Bool) : List (Nat × Word) := [(20, third), (26, answerBit bit)]

/-- Calls keep them. -/
private theorem factor_held : ∀ v ∈ factorBit bit, v.1 ∈ CoreSha.saved := by
  simp [CoreSha.saved]

/-- The code between two removals keeps them, too. -/
private theorem factor_kept {f g : Nat → Word} (kept : ∀ j ∈ withinKept, f j = g j)
    (hold : EvalHold E g) (regs : Regs (factorBit bit) g) :
    EvalHold E f ∧ Regs (factorBit bit) f :=
  ⟨hold.keep fun j mem => kept j (List.mem_append_left _ mem), fun v mem =>
    (kept v.1 (List.mem_append_right _ (List.mem_map_of_mem (f := (·.1)) mem))).trans (regs v mem)⟩

/-- The answer is pushed. -/
private theorem withinAnswered (answers : Answers p H S base)
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine (k + 2) u.mem n old room last out cap front [])
    (few : front.length ≤ 4000000) (free : front.length < cap)
    (site : EvalSite E (evalEntry + 8478) u)
    (regs : Regs (factorBit bit) u.regs) (r8 : u.regs 8 = nextPlace out front)
    (next : Checking p H lib post S base start E mine k n (encodeBool bit :: stackItems front)) :
    Served p lib post u := by
  obtain ⟨ptr, static⟩ := answers bit
  have source := h.answerItem fixed static (answer_even bit)
  have size := answer_length bit
  refine (h.spacious free).append (os := []) (spill := []) fixed source
    (by rw [size]; cases bit <;> decide) (few.trans (by decide)) ⟨by simp, by simp⟩
    (withinAppend size site.hold few ?_ site.pc (fixed.frame.room fixed.ses)
      (span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩) fixed.vecEven)
    fun w array more a done _ stage => ?_
  · exact List.forall_mem_cons.mpr ⟨r8, regs⟩
  · obtain ⟨hold, pc, r25, r26, r20, r12⟩ := done
    exact next w old room last array more _ ⟨pc, hold⟩ r25 r26 r20
      (r12.trans (congrArg word (by simp))) (by rw [stackItems_snoc]) stage

/-- The three removals and the push. -/
private theorem withinPushed (answers : Answers p H S base)
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine (k + 2) u.mem n old room last out cap
      (front ++ [value] ++ [lower] ++ [upper]) [])
    (site : EvalSite E (evalEntry + 8362) u) (few : front.length ≤ 3999997)
    (regs : Regs (factorBit bit) u.regs)
    (next : Checking p H lib post S base start E mine k n (encodeBool bit :: stackItems front)) :
    Served p lib post u := by
  have readVec := span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  have writeVec := span_part fixed.ses.write fixed.inside fixed.ses.gap
  have free : front.length < cap := by
    have := h.stack.fits
    simp only [List.length_append, List.length_singleton] at this
    omega
  -- the value is removed
  have third_ : ∀ v : State, v.pc = evalEntry + 8442 → EvalHold E v.regs →
      Regs (factorBit bit) v.regs → v.regs 13 = out →
      v.regs 15 = nextPlace out (front ++ [value]) →
      Stage H S base start E mine (k + 2) v.mem n old room last out cap (front ++ [value]) [] →
      Served p lib post v := by
    rintro ⟨pc, q, m⟩ pcX hold regs r13 r15 stage
    dsimp only at *
    subst pcX
    obtain ⟨header, -, fewer, source, -, -⟩ := stage.top fixed
    refine stage.cutTop (back := evalEntry + 8476) fixed hold regs (by decide) factor_held
      (withinPopValue (fixed.linked.work fixed.ses stage.work) hold.all.2.2.2.1 writeVec
        fixed.vecEven r13 (r15.trans (place_after _ _)) rfl fewer source
        (place_even h.even front) (stage.topVec fixed) header.first header.stop)
      (fun t there hold regs _ stage => withinAnswered answers fixed stage (by omega) free
        ⟨there.1, hold⟩ regs there.2 next) ?_
    rintro ⟨pc, q, m⟩ pcX hold regs _ stage
    dsimp only at *
    subst pcX
    obtain ⟨t, path, pc, r8, kept, same⟩ := withinValueAgain
      (fixed.linked.work fixed.ses stage.work) hold.all.2.2.2.1 readVec fixed.vecEven
      stage.stack.last
    have both := factor_kept kept hold regs
    exact .code path (withinAnswered answers fixed (same ▸ stage) (by omega) free ⟨pc, both.1⟩
      both.2 r8 next)
  -- the lower bound is removed
  have second : ∀ v : State, v.pc = evalEntry + 8404 → EvalHold E v.regs →
      Regs (factorBit bit) v.regs → v.regs 13 = out →
      v.regs 14 = nextPlace out (front ++ [value] ++ [lower]) →
      Stage H S base start E mine (k + 2) v.mem n old room last out cap
        (front ++ [value] ++ [lower]) [] → Served p lib post v := by
    rintro ⟨pc, q, m⟩ pcX hold regs r13 r14 stage
    dsimp only at *
    subst pcX
    obtain ⟨header, -, fewer, source, -, -⟩ := stage.top fixed
    refine stage.cutTop (back := evalEntry + 8438) fixed hold regs (by decide) factor_held
      (withinPopLow (fixed.linked.work fixed.ses stage.work) hold.all.2.2.2.1 writeVec
        fixed.vecEven r13 (r14.trans (place_after _ _)) rfl fewer source
        (place_even h.even _) (stage.topVec fixed) header.first header.stop)
      (fun t there hold regs _ stage => third_ t there.1 hold regs there.2.1 there.2.2 stage) ?_
    rintro ⟨pc, q, m⟩ pcX hold regs _ stage
    dsimp only at *
    subst pcX
    obtain ⟨t, path, pc, r13, r15, kept, same⟩ := withinLowAgain
      (fixed.linked.work fixed.ses stage.work) hold.all.2.2.2.1 readVec fixed.vecEven
      stage.stack.first stage.stack.last
    have both := factor_kept kept hold regs
    exact .code path (third_ t pc both.1 both.2 r13 r15 (same ▸ stage))
  -- the upper bound is removed
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  obtain ⟨header, ended, fewer, source, -, -⟩ := h.top fixed
  refine h.cutTop (back := evalEntry + 8400) fixed hold regs (by decide) factor_held
    (withinPopHigh (fixed.linked.work fixed.ses h.work) hold.all.2.2.2.1 readVec writeVec
      fixed.vecEven h.stack.first ended rfl fewer source (place_even h.even _)
      (h.topVec fixed) header.first header.stop)
    (fun t there hold regs _ stage => second t there.1 hold regs there.2.1 there.2.2 stage) ?_
  rintro ⟨pc, q, m⟩ pcX hold regs _ stage
  dsimp only at *
  subst pcX
  obtain ⟨t, path, pc, r13, r14, kept, same⟩ := withinHighAgain
    (fixed.linked.work fixed.ses stage.work) hold.all.2.2.2.1 readVec fixed.vecEven
    stage.stack.first stage.stack.last
  have both := factor_kept kept hold regs
  exact .code path (second t pc both.1 both.2 r13 r14 (same ▸ stage))

/-- The handler of the opcode. -/
private theorem withinPlace : handlerPlace (0xa5 : UInt8).toNat = 2978 := by decide

/-- OP_WITHIN. -/
theorem withinRuns : StackRuns 2 0xa5 := by
  intro p H lib S base start cell E table tx cache ctx c encode pair mine k old room data out cap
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
  · obtain ⟨pc, r, m⟩ := u
    obtain ⟨pcE, hold⟩ := site
    dsimp only at *
    subst pcE
    obtain ⟨t, path, failed⟩ := withinShort (fixed.linked.work fixed.ses h.work)
      (fixed.frame.room fixed.ses) hold.all.1 hold.all.2.2.2.1
      (span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩) fixed.vecEven h.stack.first
      h.stack.last one hold.all.2.2.2.2.2.1
      (h.cells (336#64, 8, E.altFirst) (by simp [EvalCall.cells]))
      (h.cells (344#64, 8, E.altLast) (by simp [EvalCall.cells])) fixed.errSome (err_write fixed)
      (fixed.third.now h.work) fixed.third.read
    replace done : Failing p H lib post S base start E mine k 17 := by
      rw [← at_.items] at done
      match rows, one with
      | [], _ => exact done
      | [_], _ => exact done
      | [_, _], _ => exact done
    exact .code path (Failing.next (j := 2) done fixed h hold failed (by decide))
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
  replace done : Checking p H lib post S base start E mine k s.opCount
      (encodeBool (decide (low ≤ x ∧ x < high)) :: stackItems front) := done
  simp only [List.length_append, List.length_singleton] at few
  refine withinRead around.services fixed h site (by omega) readX readL readH
    fun w siteW ratio slotX slotL slotH stage => ?_
  obtain ⟨pc, r, m⟩ := w
  obtain ⟨pcW, hold⟩ := siteW
  dsimp only at *
  subst pcW
  obtain ⟨t, path, pc, kept, r26, same⟩ := withinCompare (fixed.linked.work fixed.ses stage.work)
    (fixed.frame.room fixed.ses) hold.all.1 slotX slotL slotH smallX smallL smallH
  exact .code path (withinPushed around.services.answers fixed (same ▸ stage)
    ⟨pc, hold.keep fun j mem => kept j (List.mem_cons_of_mem _ mem)⟩ (by omega)
    (List.forall_mem_cons.mpr ⟨(kept 20 (by decide)).trans ratio,
      List.forall_mem_singleton.mpr r26⟩) done)

end BtcLean.Impl.ISA.RV64.CoreEval
