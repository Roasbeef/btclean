import BtcLean.Impl.ISA.RV64.CoreEvalMultiWalkCode
import BtcLean.Impl.ISA.X86.EvalConsensusMask

/-!
  # The removal of the operands on RV64

  After the walk a loop removes the two counts, the keys and the signatures.
  The rule against nonempty signatures of a failed check is policy, so its
  flag is clear here. While the loop runs, X8 holds that flag, X18 the answer
  of the walk and X19 the script stack. Two slots of the frame hold the
  replaced registers.

  Checked claims:
  * The steps before the loop, of one iteration and after the loop.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval.Multi

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {out last head a : Word} {E : EvalCall} {r : Nat → Word}
  {keys n c : Nat} {ok : Bool}

/-- The registers of the cleanup loop. X9 counts the operands before the
signatures. -/
def loopLive (E : EvalCall) (n keys : Nat) (ok : Bool) : List (Nat × Word) :=
  [(2, E.sp), (3, E.g 3), (4, E.g 4), (8, 0), (9, word keys), (18, if ok then 1 else 0),
    (19, E.vec), (20, third), (21, E.version), (22, E.version), (23, word E.position),
    (24, E.closed), (25, word n), (27, E.stop)]

/-- The registers of the cleanup loop one by one. -/
theorem loopLive_all (h : Regs (loopLive E n keys ok) r) :
    r 2 = E.sp ∧ r 3 = E.g 3 ∧ r 4 = E.g 4 ∧ r 8 = 0 ∧ r 9 = word keys ∧
    r 18 = (if ok then 1 else 0) ∧ r 19 = E.vec ∧ r 20 = third ∧ r 21 = E.version ∧
    r 22 = E.version ∧ r 23 = word E.position ∧ r 24 = E.closed ∧ r 25 = word n ∧
    r 27 = E.stop := by
  simpa [Regs, loopLive] using h

/-- The loop saves two registers. -/
def cleanSpills (E : EvalCall) : List (Word × Nat × Word) :=
  [(120#64, 8, E.err), (128#64, 8, E.script)]

/-- The loop gets its registers. -/
theorem cleanSetup (linked : Linked p m) (room : Room p 65776 1744 0 E.sp)
    (hold : Regs (cleanLive E n ok out last) r) (keysAt : readLE m (E.sp + 168#64) 8 = word keys)
    (flagsAt : readLE m (E.sp + 56#64) 8 = E.flags) (policy : 16384#64 &&& E.flags = 0) :
    CheckedArrives p ⟨evalEntry + 11998, r, m⟩ (fun t => t.pc = evalEntry + 12016 ∧
      Regs (loopLive E n keys ok) t.regs ∧ t.regs 13 = out ∧ t.regs 26 = last ∧
      Changes (spots E.sp [(120, 16)]) m t.mem ∧ Cells t.mem E.sp (cleanSpills E)) := by
  have ex := (linked_part linked .clean).2
  replace linked := (linked_part linked .clean).1
  simp only [Part.image] at linked ex
  obtain ⟨r2, r3, r4, r8, r9, r13, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27⟩ :=
    cleanLive_all hold
  rw [show evalEntry + 11998 = Part.clean.base + 8 by decide]
  rv_steps 3 linked ex room [r2, r18, r19, keysAt, flagsAt, policy] 26
  refine ⟨_, .refl, by dsimp only; decide, ?_, by simp [put_apply, r13], by simp [put_apply, r26],
    by slot_changes, ?_⟩
  · simp [Regs, loopLive, put_apply, *]
  · simp only [Cells, cleanSpills, List.forall_mem_cons]
    refine ⟨?_, ?_, by simp⟩ <;> rv_norm [r2]

/-- The state after one element has been dropped. An element with a block
needs a release. -/
def Dropped (E : EvalCall) (n keys : Nat) (ok : Bool) (out head a : Word) (c : Nat)
    (heap : Memory) (t : State) : Prop :=
  t.mem = heap ∧ Regs (loopLive E n keys ok) t.regs ∧
  if a = 0 then t.pc = evalEntry + 12074 ∧ t.regs 13 = out ∧ t.regs 26 = head
  else t.pc = HeapService.delete.base ∧ t.regs 1 = evalEntry + 12066 ∧ t.regs 10 = a ∧
    t.regs 11 = word c

/-- The last element is dropped. -/
private theorem cleanTake (linked : Linked p m)
    (hold : Regs (loopLive E n keys ok) r) (first : r 13 = out) (end_ : r 26 = head + 24#64)
    (differ : (head + 24#64 == out) = false)
    (write : Span p.writable E.vec 24) (even : E.vec.toNat % 8 = 0)
    (source : Span p.readable head 24) (level : head.toNat % 8 = 0)
    (apart : DisjointRead (E.vec + 8#64) 8 head 24)
    (begin_ : readLE m head 8 = a) (stop_ : readLE m (head + 16#64) 8 = a + word c) :
    CheckedArrives p ⟨Part.clean.base + 40#64, r, m⟩
      (Dropped E n keys ok out head a c (storeLE 8 m (E.vec + 8#64) head)) := by
  have ex := (linked_part linked .clean).2
  replace linked := (linked_part linked .clean).1
  simp only [Part.image] at linked ex
  obtain ⟨r2, r3, r4, r8, r9, r18, r19, r20, r21, r22, r23, r24, r25, r27⟩ := loopLive_all hold
  have w8 := field_access write even 8#64 8 (by decide) (by decide)
  have s16 := field_access source level 16#64 8 (by decide) (by decide)
  have s0 := first_access source level 8 (by decide) (by decide)
  have gap : DisjointRead (E.vec + 8#64) 8 (head + 16#64) 8 := apart.field 16 8 (by decide)
  have back : head + 24#64 + 18446744073709551592#64 = head := by
    rw [BitVec.add_assoc]
    exact BitVec.add_zero _
  have back' : head + 24#64 + 18446744073709551608#64 = head + 16#64 := by
    rw [BitVec.add_assoc]
    rfl
  by_cases none : a = 0
  · rv_steps 4 linked ex linked [r19, first, end_, differ, bne, back, begin_, none] 84
    refine ⟨_, .refl, rfl, ?_, ?_⟩
    · simp [Regs, loopLive, put_apply, *]
    · simp only
      exact ⟨by decide, by simp [put_apply, first], by simp [put_apply]⟩
  · have some : (a == 0#64) = false := by simpa using none
    rv_steps 4 linked ex linked [r19, first, end_, differ, bne, back, back', begin_, some,
      gap.read_store, stop_, X86.Counts.span, X86.Counts.distance]
    refine ⟨_, .refl, rfl, ?_, ?_⟩
    · simp [Regs, loopLive, put_apply, *]
    · simp only [none, ↓reduceIte]
      exact ⟨by dsimp only [HeapService.base]; decide, show Part.clean.base + 76#64 = _ by decide,
        by simp [put_apply], by simp [put_apply]⟩

/-- One element is removed. The code does not look at it, because the flag of
the policy rule is clear. -/
theorem cleanStep (linked : Linked p m)
    (hold : Regs (loopLive E n keys ok) r) (first : r 13 = out) (end_ : r 26 = head + 24#64)
    (small : keys < 64) (differ : (head + 24#64 == out) = false)
    (write : Span p.writable E.vec 24) (even : E.vec.toNat % 8 = 0)
    (source : Span p.readable head 24) (level : head.toNat % 8 = 0)
    (apart : DisjointRead (E.vec + 8#64) 8 head 24)
    (begin_ : readLE m head 8 = a) (stop_ : readLE m (head + 16#64) 8 = a + word c) :
    CheckedArrives p ⟨evalEntry + 12016, r, m⟩
      (Dropped E n (keys - 1) ok out head a c (storeLE 8 m (E.vec + 8#64) head)) := by
  have full := linked
  have ex := (linked_part linked .clean).2
  replace linked := (linked_part linked .clean).1
  simp only [Part.image] at linked ex
  obtain ⟨r2, r3, r4, r8, r9, r18, r19, r20, r21, r22, r23, r24, r25, r27⟩ := loopLive_all hold
  have test : ((word keys).toInt ≤ (0#64 : Word).toInt) = (keys ≤ 0) :=
    signedUpTo (n := keys) (k := 0) (by omega) (by decide)
  have next : CheckedArrives p ⟨Part.clean.base + 34#64, r, m⟩
      (Dropped E n (keys - 1) ok out head a c (storeLE 8 m (E.vec + 8#64) head)) := by
    rv_steps 1 linked ex linked [r9, test, decide_eq_true_eq] 40
    by_cases none : keys ≤ 0
    · simp only [none, ↓reduceIte]
      obtain rfl : keys = 0 := by omega
      exact cleanTake full hold first end_ differ write even source level apart begin_ stop_
    · simp only [none, ↓reduceIte]
      rv_steps 1 linked ex linked [r9, fewer (total := keys) (by omega) (by omega)] 40
      refine cleanTake full ?_ (by simp [put_apply, first]) (by simp [put_apply, end_]) differ write
        even source level apart begin_ stop_
      simp [Regs, loopLive, put_apply, *]
  rw [show evalEntry + 12016 = Part.clean.base + 26 by decide]
  cases ok
  · simp only [Bool.false_eq_true, ↓reduceIte] at r18
    rv_steps 2 linked ex linked [r18, r8, bne, show (0#64 == 0#64) = true from rfl] 34
    exact next
  · simp only [↓reduceIte] at r18
    rv_steps 1 linked ex linked [r18, r8, bne, show (1#64 == 0#64) = false from rfl] 34
    exact next

/-- After a release both ends of the stack are loaded again. -/
theorem cleanReload (linked : Linked p m) (hold : Regs (loopLive E n keys ok) r)
    (read : Span p.readable E.vec 24) (even : E.vec.toNat % 8 = 0)
    (first : readLE m E.vec 8 = out) (end_ : readLE m (E.vec + 8#64) 8 = last) :
    CheckedArrives p ⟨evalEntry + 12066, r, m⟩ (fun t => t.pc = evalEntry + 12074 ∧ t.mem = m ∧
      Regs (loopLive E n keys ok) t.regs ∧ t.regs 13 = out ∧ t.regs 26 = last) := by
  have ex := (linked_part linked .clean).2
  replace linked := (linked_part linked .clean).1
  simp only [Part.image] at linked ex
  obtain ⟨r2, r3, r4, r8, r9, r18, r19, r20, r21, r22, r23, r24, r25, r27⟩ := loopLive_all hold
  have a8 := field_access read even 8#64 8 (by decide) (by decide)
  have a0 := first_access read even 8 (by decide) (by decide)
  rw [show evalEntry + 12066 = Part.clean.base + 76 by decide]
  rv_steps 1 linked ex linked [r19, first, end_] 84
  refine ⟨_, .refl, by dsimp only; decide, rfl, ?_, by simp [put_apply], by simp [put_apply]⟩
  simp [Regs, loopLive, put_apply, *]

/-- The loop runs once for each operand. -/
theorem cleanCount (linked : Linked p m) (hold : Regs (loopLive E n keys ok) r) (some : 0 < n)
    (small : n < 64) :
    CheckedArrives p ⟨evalEntry + 12074, r, m⟩ (fun t =>
      t.pc = (if n = 1 then evalEntry + 12080 else evalEntry + 12016) ∧ t.mem = m ∧
      Regs (loopLive E (n - 1) keys ok) t.regs ∧ t.regs 13 = r 13 ∧ t.regs 26 = r 26) := by
  have ex := (linked_part linked .clean).2
  replace linked := (linked_part linked .clean).1
  simp only [Part.image] at linked ex
  obtain ⟨r2, r3, r4, r8, r9, r18, r19, r20, r21, r22, r23, r24, r25, r27⟩ := loopLive_all hold
  rw [show evalEntry + 12074 = Part.clean.base + 84 by decide]
  have none : (word (n - 1) == 0#64) = decide (n - 1 = 0) :=
    X86.Counts.same (by omega) (by decide)
  rv_steps 1 linked ex linked [r25, fewer some (show n < 2 ^ 31 by omega), bne, none] 90
  refine ⟨_, .refl, ?_, rfl, ?_, by simp [put_apply], by simp [put_apply]⟩
  · by_cases h : n = 1
    · subst h
      simp only [Nat.sub_self, ↓reduceIte, decide_true, Bool.not_true, Bool.false_eq_true]
      decide
    · simp only [h, show ¬n - 1 = 0 by omega, ↓reduceIte, decide_false, Bool.not_false]
      decide
  · simp [Regs, loopLive, put_apply, *]

/-- The registers after the cleanup. X8 holds the answer. -/
def endLive (E : EvalCall) (ok : Bool) : List (Nat × Word) :=
  [(2, E.sp), (3, E.g 3), (4, E.g 4), (8, if ok then 1 else 0), (9, E.vec), (18, E.script),
    (19, E.err), (20, third), (21, E.version), (22, E.version), (23, word E.position),
    (24, E.closed), (27, E.stop)]

/-- The registers after the cleanup one by one. -/
theorem endLive_all (h : Regs (endLive E ok) r) : r 2 = E.sp ∧ r 3 = E.g 3 ∧ r 4 = E.g 4 ∧
    r 8 = (if ok then 1 else 0) ∧ r 9 = E.vec ∧ r 18 = E.script ∧ r 19 = E.err ∧ r 20 = third ∧
    r 21 = E.version ∧ r 22 = E.version ∧ r 23 = word E.position ∧ r 24 = E.closed ∧
    r 27 = E.stop := by
  simpa [Regs, endLive] using h

/-- The saved registers are restored. The dummy element is left. -/
theorem cleanLeave (linked : Linked p m) (room : Room p 65776 1744 0 E.sp)
    (hold : Regs (loopLive E n keys ok) r) (cells : Cells m E.sp (cleanSpills E))
    (first : r 13 = out) (end_ : r 26 = last) (differ : (last == out) = false) :
    CheckedArrives p ⟨evalEntry + 12080, r, m⟩ (fun t => t.pc = evalEntry + 12092 ∧ t.mem = m ∧
      Regs (endLive E ok) t.regs ∧ t.regs 13 = out ∧ t.regs 26 = last) := by
  have ex := (linked_part linked .clean).2
  replace linked := (linked_part linked .clean).1
  simp only [Part.image] at linked ex
  obtain ⟨r2, r3, r4, r8, r9, r18, r19, r20, r21, r22, r23, r24, r25, r27⟩ := loopLive_all hold
  simp only [Cells, cleanSpills, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true] at cells
  obtain ⟨c120, c128⟩ := cells
  rw [show evalEntry + 12080 = Part.clean.base + 90 by decide]
  rv_steps 1 linked ex room [r2, r18, r19, c120, c128, first, end_, differ] 102
  refine ⟨_, .refl, by dsimp only; decide, rfl, ?_, by simp [put_apply, first],
    by simp [put_apply, end_]⟩
  simp [Regs, endLive, put_apply, *]

end BtcLean.Impl.ISA.RV64.CoreEval.Multi
