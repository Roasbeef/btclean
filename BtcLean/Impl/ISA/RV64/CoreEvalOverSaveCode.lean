import BtcLean.Impl.ISA.RV64.CoreEvalPushPart

/-!
  # The copies of OP_OVER on RV64

  Checked claims:
  * `overFew`: with fewer than two elements the handler fails.
  * `overStart`: otherwise it finds the address of the second element from
    the end.
  * `overSave`: the code copies this element to the frame and tests if the
    stack is full.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend

set_option maxRecDepth 65536

private def beginRaw := isa_region coreRV64EvalScript 4786 44
private def failRaw := isa_region coreRV64EvalScript 13758 20
private def bodyRaw := isa_region coreRV64EvalScript 5798 122
private def aStubRaw := isa_region coreRV64EvalScript 11016 8
private def smallRaw := isa_region coreRV64EvalScript 12770 28
private def byteRaw := isa_region coreRV64EvalScript 14052 16

private def beginCode := beginRaw.val
private def failCode := failRaw.val
private def bodyCode := bodyRaw.val
private def aStubCode := aStubRaw.val
private def smallCode := smallRaw.val
private def byteCode := byteRaw.val

private def beginSlice : Slice := ⟨4786, beginCode, by decide +kernel, _, by decide +kernel,
  beginRaw.property⟩
private def failSlice : Slice := ⟨13758, failCode, by decide +kernel, _, by decide +kernel,
  failRaw.property⟩
private def bodySlice : Slice := ⟨5798, bodyCode, by decide +kernel, _, by decide +kernel,
  bodyRaw.property⟩
private def aStubSlice : Slice := ⟨11016, aStubCode, by decide +kernel, _, by decide +kernel,
  aStubRaw.property⟩
private def smallSlice : Slice := ⟨12770, smallCode, by decide +kernel, _, by decide +kernel,
  smallRaw.property⟩
private def byteSlice : Slice := ⟨14052, byteCode, by decide +kernel, _, by decide +kernel,
  byteRaw.property⟩

/-- OP_OVER finds too few elements. -/
theorem overFew : FewCode 4786 1 := by
  rv_few_code 1 beginSlice beginCode failSlice failCode 2793926

/-- OP_OVER finds the address of the first element that it copies. -/
theorem overStart : CopyStart 4786 5804 2 := by
  start_code 2 1 beginSlice beginCode 2793926 bodySlice bodyCode 6

/-- The state between the copy and the push. X26 has the end of the stack and
X25 the size of the element. X14 is zero if the element is empty. The code has
three places for the push: for a full stack, for an empty element and for the
others. -/
def OverReady (E : EvalCall) (len : Nat) (v : State) : Prop :=
  EvalHold E v.regs ∧ Regs (atEnd v.mem E.vec ++ [(25, word len), (20, third)]) v.regs ∧
    v.pc = evalEntry + BitVec.ofNat 64
      (if readLE v.mem (E.vec + 16#64) 8 = readLE v.mem (E.vec + 8#64) 8 then 5918
        else if len = 0 then 12796 else 11478) ∧ (len = 0 → v.regs 14 = 0#64)

private theorem aEnter : SaveEnter 5804 5850 25 672#64 [(20, third)] := by
  save_enter bodySlice bodyCode 6 aStubSlice aStubCode 672 5

private theorem aTaken : ∀ p, TakenCode p (evalEntry + 5850#64) := by
  copy_taken bodySlice bodyCode 52 54

private theorem aHold : SaveHold 5850 5896 12770 25 672#64 [(20, third)]
    (fun n => [(25, word n), (20, third)])
    (fun a n b => [(15, b), (11, a), (12, 1#64), (14, word n), (20, third)]) := by
  rv_save_hold bodySlice bodyCode 54 2 2

/-- The end of the contents is stored, and the code compares the end of the
stack with the end of its block. -/
private theorem overLast {p : Permissions} {E : EvalCall} {out b : Word} {total cap len : Nat}
    {t : State} {heap : Memory} (some : len ≠ 0) (same : t.mem = heap)
    (body : Body p heap E out total cap)
    (site : Reach E 5904 [(15, b), (13, out + word (24 * cap)), (26, out + word (24 * total)),
      (25, word len), (20, third)] t) : CheckedArrives p t fun v =>
      v.mem = storeLE 8 heap (E.sp + 680#64) (b + word len) ∧ OverReady E len v := by
  subst same
  obtain ⟨pc, r, m⟩ := t
  obtain ⟨⟨pcE, hold⟩, regs⟩ := site
  dsimp only at *
  subst pcE
  simp only [Regs, List.forall_mem_cons] at regs
  obtain ⟨r2, -, -, r9, -⟩ := hold.all
  have room := body.room
  have last := body.last
  have stop := body.stop
  have away := body.awayVec
  refine enterSlice bodySlice bodyCode 106 body.linked rfl (by decide) fun code ex => ?_
  by_cases full : out + word (24 * cap) = out + word (24 * total)
  · have same : (out + word (24 * cap) == out + word (24 * total)) = true := by simp [full]
    rv_steps 2 code ex room [r2, regs, same]
    refine ⟨_, .refl, by rv_norm [BitVec.add_zero], hold.keep (by simp [evalKept, put_apply]),
      by simp (disch := decide) [Regs, atEnd, put_apply, regs, foreignField away, last], ?_,
      fun none => absurd none some⟩
    dsimp only
    simp (disch := decide) only [foreignField away, last, stop]
    rw [ite_eq_left full]
    decide
  · have same : (out + word (24 * cap) == out + word (24 * total)) = false := by simpa using full
    rv_steps 3 code ex room [r2, regs, same]
    refine ⟨_, .refl, by rv_norm [BitVec.add_zero], hold.keep (by simp [evalKept, put_apply]),
      by simp (disch := decide) [Regs, atEnd, put_apply, regs, foreignField away, last], ?_,
      fun none => absurd none some⟩
    dsimp only
    simp (disch := decide) only [foreignField away, last, stop]
    rw [ite_eq_right full, ite_eq_right some]
    decide

/-- The copy of at most one byte. -/
private theorem overFew_ {p : Permissions} {E : EvalCall} {out ptr b : Word} {total cap len : Nat}
    {r : Nat → Word} {m : Memory} (few : len ≤ 1) (body : Body p m E out total cap)
    (body1 : Body p (copiedOne m b ptr len) E out total cap) (hold : EvalHold E r)
    (regs : Regs [(15, b), (11, ptr), (12, 1#64), (14, word len), (20, third)] r)
    (access : len = 1 → DataAccess p.readable ptr 1 ∧ DataAccess p.writable b 1) :
    CheckedArrives p ⟨evalEntry + 12770#64, r, m⟩ fun v =>
      v.mem = storeLE 8 (copiedOne m b ptr len) (E.sp + 672#64 + 8#64) (b + word len) ∧
        OverReady E len v := by
  simp only [Regs, List.forall_mem_cons] at regs
  obtain ⟨r2, -, -, r9, -⟩ := hold.all
  have room := body.room
  have last := body.last
  have stop := body.stop
  have away := body.awayVec
  have v8 := field_access body.readVec body.evenVec 8#64 8 (by decide) (by decide)
  have v16 := field_access body.readVec body.evenVec 16#64 8 (by decide) (by decide)
  refine enterSlice smallSlice smallCode 0 body.linked rfl (by decide) fun code ex => ?_
  by_cases one : len = 1
  · subst one
    have access := access rfl
    have from_ := access.1
    have into := access.2
    rv_steps 1 code ex body.linked [r9, last, stop, regs, show (word 1 == 1#64) = true by decide]
    refine enterSlice byteSlice byteCode 0 body.linked rfl (by decide) fun code ex => ?_
    rv_steps 2 code ex body.linked [regs]
    exact overLast (by decide) (by simp [copiedOne]) body1 ⟨⟨by dsimp only; decide,
      hold.keep (by simp [evalKept, put_apply])⟩, by simp [Regs, put_apply, regs, word]⟩
  · have none : len = 0 := by omega
    subst none
    simp only [copiedOne, one, ite_false] at body1 ⊢
    by_cases full : out + word (24 * cap) = out + word (24 * total)
    · have same : (out + word (24 * total) == out + word (24 * cap)) = true := by simp [full]
      rv_steps 4 code ex room [r2, r9, last, stop, regs, same, bne,
        show (word 0 == 1#64) = false by decide]
      refine ⟨_, .refl, by rv_norm [BitVec.add_zero], hold.keep (by simp [evalKept, put_apply]),
        by simp (disch := decide) [Regs, atEnd, put_apply, regs, foreignField away, last], ?_,
        fun _ => by simp [put_apply, regs, word]⟩
      dsimp only
      simp (disch := decide) only [foreignField away, last, stop]
      rw [ite_eq_left full]
      decide
    · have same : (out + word (24 * total) == out + word (24 * cap)) = false := by
        exact beq_eq_false_iff_ne.mpr fun eq => full eq.symm
      rv_steps 3 code ex room [r2, r9, last, stop, regs, same, bne,
        show (word 0 == 1#64) = false by decide]
      refine ⟨_, .refl, by rv_norm [BitVec.add_zero], hold.keep (by simp [evalKept, put_apply]),
        by simp (disch := decide) [Regs, atEnd, put_apply, regs, foreignField away, last], ?_,
        fun _ => by simp [put_apply, regs, word]⟩
      dsimp only
      simp (disch := decide) only [foreignField away, last, stop]
      rw [ite_eq_right full]
      decide

/-- The code after memmove. -/
private theorem overMany {p : Permissions} {E : EvalCall} {out b : Word} {total cap len : Nat}
    {r : Nat → Word} {m : Memory} (some : len ≠ 0) (body : Body p m E out total cap)
    (hold : EvalHold E r) (regs : Regs [(25, word len), (20, third)] r) (block : r 10 = b) :
    CheckedArrives p ⟨evalEntry + 5896#64, r, m⟩ fun v =>
      v.mem = storeLE 8 m (E.sp + 672#64 + 8#64) (b + word len) ∧ OverReady E len v := by
  simp only [Regs, List.forall_mem_cons] at regs
  obtain ⟨r2, -, -, r9, -⟩ := hold.all
  have last := body.last
  have stop := body.stop
  have v8 := field_access body.readVec body.evenVec 8#64 8 (by decide) (by decide)
  have v16 := field_access body.readVec body.evenVec 16#64 8 (by decide) (by decide)
  refine enterSlice bodySlice bodyCode 98 body.linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex body.linked [r9, last, stop, block] 106
  exact overLast some rfl body ⟨⟨by dsimp only; decide,
    hold.keep (by simp [evalKept, put_apply])⟩, by simp [Regs, put_apply, regs]⟩

/-- The copy of OP_OVER. -/
theorem overSave {p : Permissions} {E : EvalCall} {out src ptr : Word} {count total cap len : Nat}
    {u : State} (at_ : src = out + word (24 * count)) (size : total = count + 2) (short : len ≤ 520)
    (site : Reach E 5804 [(8, src), (20, third)] u) :
    SaveCode p E out total cap src 672#64 ptr len u (evalEntry + 5850#64) (evalEntry + 5896#64)
      (evalEntry + 12770#64) [(8, src), (25, word len), (20, third)] [(25, word len), (20, third)]
      (fun b => [(15, b), (11, ptr), (12, 1#64), (14, word len), (20, third)])
      (OverReady E len) :=
  have lt : count < total := by omega
  ⟨by decide, by simp [saved], fun body begin_ end_ => aEnter at_ lt short site body begin_ end_,
    aTaken p, fun _ _ _ body begin_ end_ holdR regs block =>
      aHold at_ lt short body begin_ end_ holdR regs block,
    fun few _ _ _ body body1 hold regs access => overFew_ few body body1 hold regs fun one =>
      ⟨(access one).1, (access one).2.1⟩,
    fun many _ _ _ body hold regs block => overMany (by omega) body hold regs block⟩

end BtcLean.Impl.ISA.RV64.CoreEval
