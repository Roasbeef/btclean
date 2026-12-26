import BtcLean.Impl.ISA.RV64.CoreEvalMoveSite
import BtcLean.Impl.ISA.RV64.CoreEvalMultiCounts
import BtcLean.Impl.ISA.RV64.CoreEvalSaveSite

/-!
  # The loop of OP_ROLL on RV64

  After the copy the code moves every header above the element down by one
  place and removes the last header.

  Checked claims:
  * `rollEnter`: X8 gets the address of the first header that moves. If there
    is none, the code goes on after the loop.
  * `rollMove` and `rollNext`: one step of the loop and the test after it.
  * `rollPop` and `rollBack`: the last header leaves the stack.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)

set_option maxRecDepth 65536

private def rollRaw := isa_region coreRV64EvalScript 12212 130
private def stubRaw := isa_region coreRV64EvalScript 12678 8

private def rollCode := rollRaw.val
private def stubCode := stubRaw.val

private def rollSlice : Slice := ⟨12212, rollCode, by decide +kernel, _, by decide +kernel,
  rollRaw.property⟩
private def stubSlice : Slice := ⟨12678, stubCode, by decide +kernel, _, by decide +kernel,
  stubRaw.property⟩

variable {p : Permissions} {m : Memory} {E : EvalCall} {out head a : Word} {u : State}
  {r : Nat → Word} {count cap c i n : Nat}

/-- The registers in the loop. X8 has the header `count` that moves next, and X26
the number of headers that still move. -/
def rollRegs (out : Word) (count n : Nat) : List (Nat × Word) :=
  [(8, out + word (24 * count)), (26, word n), (20, third)]

/-- The state after the loop. X25 has the end of the stack. -/
def Rolled (E : EvalCall) (stop : Word) (t : State) : Prop :=
  Reach E 12302 [(25, stop), (20, third)] t

/-- The code before the loop. Without a header to move it skips the loop. -/
theorem rollEnter (b : Body p u.mem E out (count + n) cap)
    (site : Reach E 12212 [(25, out + word (24 * (count + n))), (26, word n), (20, third)] u) :
    CheckedArrives p u fun t => t.mem = u.mem ∧
      if n = 0 then Rolled E (out + word (24 * (count + n))) t
      else Reach E 12240 (rollRegs out count n) t := by
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨⟨pcE, hold⟩, regs⟩ := site
  dsimp only at *
  subst pcE
  simp only [Regs, List.forall_mem_cons] at regs
  have fits := b.fits
  have small := b.small
  have back : word (24 * (count + n)) + -word (24 * n) = word (24 * count) := by
    rw [Multi.fromEnd' (by omega)]
    congr 1
    omega
  refine enterSlice rollSlice rollCode 0 b.linked rfl (by decide) fun code ex => ?_
  by_cases none : n = 0
  · have same : (out + word (24 * count) == out + word (24 * (count + n))) = true := by
      simp [none]
    rv_steps 1 code ex b.linked [regs, Multi.headerOffset, back, same]
    refine ⟨_, .refl, rfl, ?_⟩
    rw [ite_eq_left none]
    exact ⟨⟨by dsimp only; decide, hold.keep (by simp [evalKept, put_apply])⟩,
      by simp [Regs, put_apply, regs]⟩
  · have differ : (out + word (24 * count) == out + word (24 * (count + n))) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq, BitVec.add_right_inj]
      intro eq
      have := congrArg BitVec.toNat eq
      rw [X86.Counts.value (by omega), X86.Counts.value (by omega)] at this
      omega
    have positive : ((0#64 : Word).toInt < (word (24 * n)).toInt) = True := by
      rw [signedOver (k := 0) (by omega) (by decide)]
      exact eq_true (by omega)
    have other : ((word (24 * n)).toInt ≤ (0#64 : Word).toInt) = False := by
      rw [signedUpTo (k := 0) (by omega) (by decide)]
      exact eq_false (by omega)
    rv_steps 2 code ex b.linked [regs, Multi.headerOffset, back, differ, positive, other,
      Multi.quotient (n := n) (by omega)]
    refine ⟨_, .refl, rfl, ?_⟩
    rw [ite_eq_right none]
    exact ⟨⟨by dsimp only; decide, hold.keep (by simp [evalKept, put_apply])⟩,
      by simp [Regs, rollRegs, put_apply, regs]⟩

/-- The code moves one header down by one place. -/
theorem rollMove : MoveCode (24 * 1) 12240 12290 := by
  intro p m E dst a0 b0 b1 b2 c r linked room R W even at_ h0 h2 h3 h4 h5
  simp only [word, Nat.reduceMul, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
    at R W at_ h3 h4 h5 ⊢
  obtain ⟨⟨R0, R1, R2⟩, R3, R4, R5⟩ := twoFields R even
  obtain ⟨⟨W0, W1, W2⟩, W3, W4, W5⟩ := twoFields W even
  refine enterSlice rollSlice rollCode 28 linked rfl (by decide) fun code ex => ?_
  rv_steps 6 code ex room [at_, h0, h2, h3, h4, h5]
  generalize heapEq : storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m
    dst b0) (dst + 8#64) b1) (dst + 16#64) b2) (dst + 24#64) 0#64) (dst + 32#64) 0#64)
    (dst + 40#64) 0#64 = heap at *
  have built : Changes ((dst, 24) :: (dst + 24#64, 24) :: spots E.sp []) m heap := by
    rw [← heapEq]
    repeat first
      | with_reducible exact Changes.refl
      | with_reducible refine objectStore ?_ _ (by decide)
      | with_reducible refine objectStoreFirst ?_ (by decide)
      | with_reducible refine secondStore ?_ _ (by decide)
  have fields : (readLE heap dst 8 = b0 ∧ readLE heap (dst + 8#64) 8 = b1 ∧
      readLE heap (dst + 16#64) 8 = b2) ∧ readLE heap (dst + 24#64) 8 = 0#64 ∧
      readLE heap (dst + 32#64) 8 = 0#64 ∧ readLE heap (dst + 40#64) 8 = 0#64 := by
    rw [← heapEq]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> rv_norm [BitVec.add_zero]
  by_cases none : a0 = 0#64
  · subst none
    rv_steps 1 code ex room [beq_self_eq_true]
    refine ⟨_, .refl, built, fields.1, fields.2, by simp [saved, put_apply], ?_⟩
    dsimp only
    decide
  · have some : (a0 == 0#64) = false := by simpa using none
    rv_steps 2 code ex room [some, X86.Counts.distance]
    refine ⟨_, .refl, built, fields.1, fields.2, by simp [saved, put_apply], ?_⟩
    rw [ite_eq_right none]
    exact ⟨by dsimp only [HeapService.base]; decide, rfl, rfl, rfl⟩

/-- The loop goes on to the next header or ends. -/
theorem rollNext (b : Body p u.mem E out count cap) (small : n < 8000512)
    (site : Reach E 12290 (rollRegs out i (n + 1)) u) :
    CheckedArrives p u fun t => t.mem = u.mem ∧
      if n = 0 then Rolled E (out + word (24 * count)) t
      else Reach E 12240 (rollRegs out (i + 1) n) t := by
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨⟨pcE, hold⟩, regs⟩ := site
  dsimp only at *
  subst pcE
  simp only [Regs, rollRegs, List.forall_mem_cons] at regs
  have r9 := hold.all.2.2.2.1
  have last := b.last
  have v8 := field_access b.readVec b.evenVec 8#64 8 (by decide) (by decide)
  have next : out + (word (24 * i) + 24#64) = out + word (24 * (i + 1)) := by
    rw [Nat.mul_add, ← X86.Counts.add]
  have less := Multi.lessOne (n := n + 1) (by omega)
  rw [Nat.add_sub_cancel] at less
  refine enterSlice rollSlice rollCode 78 b.linked rfl (by decide) fun code ex => ?_
  by_cases none : n = 0
  · subst none
    rv_steps 2 code ex b.linked [regs, less, next, r9, last, bne,
      show (word 0 == 0#64) = true from rfl] 90
    refine ⟨_, .refl, rfl, ?_⟩
    exact ⟨⟨by dsimp only; decide, hold.keep (by simp [evalKept, put_apply])⟩,
      by simp [Regs, put_apply, regs]⟩
  · have some : (word n == 0#64) = false := by
      rw [X86.Counts.same (n := n) (k := 0) (by omega) (by decide)]
      simpa using none
    rv_steps 1 code ex b.linked [regs, less, next, some, bne]
    refine ⟨_, .refl, rfl, ?_⟩
    rw [ite_eq_right none]
    exact ⟨⟨by dsimp only; decide, hold.keep (by simp [evalKept, put_apply])⟩,
      by simp [Regs, rollRegs, put_apply, regs]⟩

/-- The last header leaves the stack. -/
theorem rollPop (linked : Linked p u.mem) (site : Rolled E (head + 24#64) u)
    (write : Span p.writable E.vec 24) (even : E.vec.toNat % 8 = 0)
    (source : Span p.readable head 24) (headEven : head.toNat % 8 = 0)
    (apart : Apart (E.vec, 24) (head, 24))
    (begin_ : readLE u.mem head 8 = a) (stop_ : readLE u.mem (head + 16#64) 8 = a + word c) :
    CheckedArrives p u fun t => t.mem = storeLE 8 u.mem (E.vec + 8#64) head ∧ EvalHold E t.regs ∧
      Regs [(20, third)] t.regs ∧
      if a = 0 then t.pc = evalEntry + 8742#64 ∧ t.regs 25 = head
      else t.pc = (HeapService.delete).base ∧ t.regs 1 = evalEntry + 12330#64 ∧ t.regs 10 = a ∧
        t.regs 11 = word c := by
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨⟨pcE, hold⟩, regs⟩ := site
  dsimp only at *
  subst pcE
  simp only [Regs, List.forall_mem_cons] at regs
  have r9 := hold.all.2.2.2.1
  have w8 := field_access write even 8#64 8 (by decide) (by decide)
  have s16 := field_access source headEven 16#64 8 (by decide) (by decide)
  have s0 := first_access source headEven 8 (by decide) (by decide)
  have gap (h : Memory) (v : Word) :
      readLE (storeLE 8 h (E.vec + 8#64) v) (head + 16#64) 8 = readLE h (head + 16#64) 8 :=
    apart.fields (k := 8) (n := 8) 8#64 16#64 (by decide) (by decide)
  refine enterSlice rollSlice rollCode 90 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex linked [regs, r9, begin_]
  by_cases none : a = 0#64
  · subst none
    rv_steps 1 code ex linked [beq_self_eq_true]
    refine enterSlice stubSlice stubCode 0 (linked.write (accessSpan w8)) rfl (by decide)
      fun code ex => ?_
    rv_steps 1 code ex linked []
    refine ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]),
      by simp [Regs, put_apply, regs], ?_⟩
    exact ⟨by dsimp only; decide, by simp [put_apply]⟩
  · have full : (a == 0#64) = false := by simpa using none
    rv_steps 2 code ex linked [full, regs, gap, stop_, X86.Counts.distance]
    refine ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]),
      by simp [Regs, put_apply, regs], ?_⟩
    rw [ite_eq_right none]
    exact ⟨by dsimp only [HeapService.base]; decide, rfl, rfl, rfl⟩

/-- After the release the end of the stack is read again. -/
theorem rollBack (b : Body p m E out count cap) (hold : EvalHold E r)
    (regs : Regs [(20, third)] r) : CheckedArrives p ⟨evalEntry + 12330#64, r, m⟩ fun t =>
      t.mem = m ∧ Reach E 8742 [(25, readLE m (E.vec + 8#64) 8), (20, third)] t := by
  simp only [Regs, List.forall_mem_cons] at regs
  have r9 := hold.all.2.2.2.1
  have v8 := field_access b.readVec b.evenVec 8#64 8 (by decide) (by decide)
  refine enterSlice rollSlice rollCode 118 b.linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex b.linked [r9]
  exact ⟨_, .refl, rfl, ⟨by dsimp only; decide, hold.keep (by simp [evalKept, put_apply])⟩,
    by simp [Regs, put_apply, regs]⟩

end BtcLean.Impl.ISA.RV64.CoreEval
