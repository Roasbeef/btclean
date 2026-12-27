import BtcLean.Impl.ISA.RV64.CoreCompareLibrary
import BtcLean.Impl.ISA.RV64.CoreEvalOperands

/-!
  # The code of EQUAL on RV64

  The handler compares the last two elements and removes them. The answer
  stays in X8.

  Checked claims:
  * The machine steps before and after each call.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {E : EvalCall} {out a b head : Word} {r : Nat → Word}
  {n j c count : Nat}

/-- The two operands are found, and their lengths are compared. Operands of
the same length go to memcmp, unless they are empty. -/
theorem equalSizes (linked : Linked p m) (hold : EvalHold E r) (one : r 8 = 1)
    (r25 : r 25 = out) (r26 : r 26 = head + 48#64) (r15 : r 15 = word (24 * (count + 2)))
    (at_ : head = out + word (24 * count)) (small : count ≤ 8000000)
    (source : Span p.readable head 24) (source' : Span p.readable (head + 24#64) 24)
    (even : head.toNat % 8 = 0)
    (begin_ : readLE m head 8 = a) (end_ : readLE m (head + 8#64) 8 = a + word n)
    (begin' : readLE m (head + 24#64) 8 = b) (end' : readLE m (head + 32#64) 8 = b + word j)
    (short : n ≤ 520) (short' : j ≤ 520) :
    CheckedArrives p ⟨evalEntry + 6162, r, m⟩ fun t => t.mem = m ∧ EvalHold E t.regs ∧
      Regs [(20, r 20), (25, out), (26, head + 48#64)] t.regs ∧
      if n = j ∧ n ≠ 0 then t.pc = coreRV64MemcmpPLTBase ∧ t.regs 1 = evalEntry + 11180 ∧
        t.regs 10 = a ∧ t.regs 11 = b ∧ t.regs 12 = word n
      else t.pc = evalEntry + 6194 ∧ t.regs 8 = if n = j then 1 else 0 := by
  obtain ⟨total, back, size, many, carry, -⟩ := two_operands at_ small
  have even' : (head + 24#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega
  have s8 := field_access source even 8#64 8 (by decide) (by decide)
  have s0 := first_access source even 8 (by decide) (by decide)
  have t0 := first_access source' even' 8 (by decide) (by decide)
  have t8 : DataAccess p.readable (head + 32#64) 8 := by
    have := field_access source' even' 8#64 8 (by decide) (by decide)
    rwa [BitVec.add_assoc] at this
  have same : (word n == word j) = decide (n = j) := X86.Counts.same (by omega) (by omega)
  have low : word (24 * (count + 2)) + (18446744073709551568#64 + out) = head := by
    rw [BitVec.add_comm _ out, ← BitVec.add_assoc, back]
    bv_omega
  have high : word (24 * (count + 2)) + (18446744073709551592#64 + out) = head + 24#64 := by
    rw [BitVec.add_comm _ out, ← BitVec.add_assoc, back]
    bv_omega
  have low8 : word (24 * (count + 2)) + (18446744073709551568#64 + (out + 8#64)) =
      head + 8#64 := by
    rw [← BitVec.add_assoc _ out, ← BitVec.add_assoc _ _ (8#64), low]
  have high8 : word (24 * (count + 2)) + (18446744073709551592#64 + (out + 8#64)) =
      head + 32#64 := by
    rw [← BitVec.add_assoc _ out, ← BitVec.add_assoc _ _ (8#64), high, BitVec.add_assoc]
    rfl
  refine enterPiece .compare 0 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r25, r26, r15, low, high, low8, high8, begin_, end_, begin', end',
    X86.Counts.distance, X86.Counts.span, same, bne]
  by_cases eq : n = j
  · subst eq
    simp only [true_and, ↓reduceIte]
    rv_norm [decide_true]
    rv_steps 1 code ex linked [r25]
    refine enterPiece .mid 786 linked (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    have test := X86.Counts.same (n := n) (k := 0) (by omega) (by decide)
    rw [show word 0 = 0#64 from rfl] at test
    by_cases none : n = 0
    · subst none
      have zero : (word 0 == 0#64) = true := rfl
      rv_steps 2 code ex linked [zero, bne]
      exact ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]),
        by simp [Regs, put_apply, r25, r26], by dsimp only; decide, one⟩
    · rv_steps 2 code ex linked [test, none, bne]
      simp only [none, ne_eq, not_false_eq_true, ↓reduceIte]
      exact ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]),
        by simp [Regs, put_apply, r25, r26], by dsimp only; decide, rfl, rfl, rfl, rfl⟩
  · simp only [eq, false_and, ↓reduceIte]
    rv_norm [eq]
    rv_steps 1 code ex linked [r25] 32
    exact ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]), by simp [Regs, put_apply, r25,
      r26], by dsimp only; decide, rfl⟩

/-- The result of memcmp becomes the answer. -/
theorem equalAnswer (linked : Linked p m) :
    CheckedArrives p ⟨evalEntry + 11180, r, m⟩ fun t => t.pc = evalEntry + 6194 ∧ t.mem = m ∧
      (∀ j, j ≠ 8 → j ≠ 0 → t.regs j = r j) ∧
      t.regs 8 = if r 10 = 0 then 1 else 0 := by
  refine enterPiece .mid 800 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked []
  refine ⟨_, .refl, by dsimp only; decide, rfl, by simp +contextual [put_apply], ?_⟩
  by_cases zero : r 10 = 0
  · simp [put_apply, zero]
  · have : r 10 ≠ 0#64 := zero
    have : (r 10).toNat ≠ 0 := fun eq => this (BitVec.eq_of_toNat_eq eq)
    have few : ¬(r 10).toNat < (1 : Word).toNat := by simpa using this
    simp only [put_apply, zero, few]
    rfl

/-- The header `q` of an element can be read after the new end of the stack
has been stored. -/
theorem header_reads {q : Word} (source : Span p.readable q 24) (even : q.toNat % 8 = 0)
    (apart : Apart (E.vec, 24) (q, 24)) (stop : readLE m (q + 16#64) 8 = b + word c) (v : Word) :
    DataAccess p.readable q 8 ∧ DataAccess p.readable (q + 16#64) 8 ∧
      readLE (storeLE 8 m (E.vec + 8#64) v) (q + 16#64) 8 = b + word c :=
  ⟨first_access source even 8 (by decide) (by decide),
    field_access source even 16#64 8 (by decide) (by decide),
    (apart.fields (k := 8) (n := 8) 8#64 16#64 (by decide) (by decide)).trans stop⟩

/-- The last element is removed. Its header is at `q`. -/
theorem equalFirst {q : Word} (linked : Linked p m) (hold : EvalHold E r)
    (differ : (q + 24#64 == out) = false) (regs : Regs [(8, a), (20, third)] r)
    (r25 : r 25 = out) (r26 : r 26 = q + 24#64)
    (write : Span p.writable E.vec 24) (even : E.vec.toNat % 8 = 0)
    (source : Span p.readable q 24) (headEven : q.toNat % 8 = 0) (apart : Apart (E.vec, 24) (q, 24))
    (begin_ : readLE m q 8 = b) (stop : readLE m (q + 16#64) 8 = b + word c) :
    CheckedArrives p ⟨evalEntry + 6194, r, m⟩ fun t =>
      t.mem = storeLE 8 m (E.vec + 8#64) q ∧ EvalHold E t.regs ∧
      Regs [(8, a), (20, third)] t.regs ∧
      if b = 0 then t.pc = evalEntry + 6234 ∧ t.regs 15 = q ∧ t.regs 25 = out
      else t.pc = (HeapService.delete).base ∧ t.regs 1 = evalEntry + 6228 ∧ t.regs 10 = b ∧
        t.regs 11 = word c := by
  obtain ⟨r2, r3, r4, r9, -⟩ := hold.all
  simp only [Regs, List.forall_mem_cons] at regs
  obtain ⟨r8, r20, -⟩ := regs
  have x8 := field_access write even 8#64 8 (by decide) (by decide)
  obtain ⟨t0, t16, stop'⟩ := header_reads source headEven apart stop q
  refine enterPiece .compare 32 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 3 code ex linked [r9, r25, r26, begin_, differ, bne]
  by_cases none : b = 0#64
  · rv_norm [none, beq_self_eq_true]
    exact ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]),
      by simp [Regs, put_apply, r8, r20], by dsimp only; decide, rfl, r25⟩
  · have null : (b == 0#64) = false := by simpa using none
    rv_norm [null]
    rv_steps 1 code ex linked [r26, stop', X86.Counts.distance, X86.Counts.span]
    refine ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]),
      by simp [Regs, put_apply, r8, r20], ?_⟩
    rw [ite_eq_right none]
    exact ⟨by dsimp only [HeapService.base]; decide, rfl, rfl, rfl⟩

/-- After a release the ends of the stack are read again. -/
theorem equalBetween (linked : Linked p m) (hold : EvalHold E r)
    (read : Span p.readable E.vec 24) (even : E.vec.toNat % 8 = 0) :
    CheckedArrives p ⟨evalEntry + 6228, r, m⟩ fun t => t.pc = evalEntry + 6234 ∧ t.mem = m ∧
      (∀ j, j ≠ 15 → j ≠ 25 → t.regs j = r j) ∧ t.regs 15 = readLE m (E.vec + 8#64) 8 ∧
      t.regs 25 = readLE m E.vec 8 := by
  have r9 := hold.all.2.2.2.1
  have v8 := field_access read even 8#64 8 (by decide) (by decide)
  have v0 := first_access read even 8 (by decide) (by decide)
  refine enterPiece .compare 66 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r9] 72
  exact ⟨_, .refl, by dsimp only; decide, rfl, by simp +contextual [put_apply], rfl, rfl⟩

/-- The other operand is removed. -/
theorem equalSecond {q : Word} (linked : Linked p m) (hold : EvalHold E r)
    (differ : (q + 24#64 == out) = false) (regs : Regs [(8, a), (20, third)] r)
    (r25 : r 25 = out) (r15 : r 15 = q + 24#64)
    (write : Span p.writable E.vec 24) (even : E.vec.toNat % 8 = 0)
    (source : Span p.readable q 24) (headEven : q.toNat % 8 = 0) (apart : Apart (E.vec, 24) (q, 24))
    (begin_ : readLE m q 8 = b) (stop : readLE m (q + 16#64) 8 = b + word c) :
    CheckedArrives p ⟨evalEntry + 6234, r, m⟩ fun t =>
      t.mem = storeLE 8 m (E.vec + 8#64) q ∧ EvalHold E t.regs ∧
      Regs [(8, a), (20, third)] t.regs ∧
      if b = 0 then t.pc = evalEntry + 6274 ∧ t.regs 25 = q
      else t.pc = (HeapService.delete).base ∧ t.regs 1 = evalEntry + 6270 ∧ t.regs 10 = b ∧
        t.regs 11 = word c := by
  obtain ⟨r2, r3, r4, r9, -⟩ := hold.all
  simp only [Regs, List.forall_mem_cons] at regs
  obtain ⟨r8, r20, -⟩ := regs
  have x8 := field_access write even 8#64 8 (by decide) (by decide)
  obtain ⟨t0, t16, stop'⟩ := header_reads source headEven apart stop q
  have other : (out == q + 24#64) = false := (BEq.comm).trans differ
  refine enterPiece .compare 72 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 3 code ex linked [r9, r25, r15, begin_, other, bne]
  by_cases none : b = 0#64
  · rv_norm [none, beq_self_eq_true]
    exact ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]),
      by simp [Regs, put_apply, r8, r20], by dsimp only; decide, rfl⟩
  · have null : (b == 0#64) = false := by simpa using none
    rv_norm [null]
    rv_steps 1 code ex linked [r15, stop', X86.Counts.distance, X86.Counts.span]
    refine ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]),
      by simp [Regs, put_apply, r8, r20], ?_⟩
    rw [ite_eq_right none]
    exact ⟨by dsimp only [HeapService.base]; decide, rfl, rfl, rfl⟩

/-- After its release the end of the stack is read again. -/
theorem equalRemoved (linked : Linked p m) (hold : EvalHold E r)
    (read : Span p.readable E.vec 24) (even : E.vec.toNat % 8 = 0) :
    CheckedArrives p ⟨evalEntry + 6270, r, m⟩ fun t => t.pc = evalEntry + 6274 ∧ t.mem = m ∧
      (∀ j, j ≠ 25 → t.regs j = r j) ∧ t.regs 25 = readLE m (E.vec + 8#64) 8 := by
  have r9 := hold.all.2.2.2.1
  have v8 := field_access read even 8#64 8 (by decide) (by decide)
  refine enterPiece .compare 108 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r9] 112
  exact ⟨_, .refl, by dsimp only; decide, rfl, by simp +contextual [put_apply], rfl⟩

/-- EQUAL is finished. EQUALVERIFY tests its answer. -/
theorem equalEnd {op : Nat} (linked : Linked p m) (room : Room p 65776 1744 0 E.sp)
    (hold : EvalHold E r) (named : op = 0x87 ∨ op = 0x88)
    (opcode : readLE m (E.sp + 204#64) 4 = word op) :
    CheckedArrives p ⟨evalEntry + 6420, r, m⟩ fun t => t.mem = m ∧ EvalHold E t.regs ∧
      t.regs 20 = r 20 ∧ t.regs 8 = r 8 ∧ t.pc = if op = 0x87 then evalEntry + 3884
        else if r 8 = 0 then evalEntry + 15818 else evalEntry + 6436 := by
  obtain ⟨r2, -⟩ := hold.all
  refine enterPiece .compare 258 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rcases named with rfl | rfl
  · have same : (word 0x87 == 136#64) = false := by decide
    have signed : BitVec.signExtend 64 (BitVec.truncate 32 (word 0x87)) = word 0x87 := by decide
    rv_steps 1 code ex room [r2, opcode, same, signed, bne]
    exact ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]), rfl, rfl,
      by dsimp only; decide⟩
  · have same : (word 0x88 == 136#64) = true := by decide
    have signed : BitVec.signExtend 64 (BitVec.truncate 32 (word 0x88)) = word 0x88 := by decide
    rv_steps 1 code ex room [r2, opcode, same, signed, bne]
    by_cases zero : r 8 = 0#64
    · rv_steps 2 code ex room [zero, bne, beq_self_eq_true]
      exact ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]), rfl, zero,
        by dsimp only; decide⟩
    · have some : (r 8 == 0#64) = false := by simpa using zero
      rv_steps 1 code ex room [some, bne]
      refine ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]), rfl, rfl, ?_⟩
      rw [ite_eq_right zero]
      dsimp only
      decide

/-- EQUALVERIFY fails on a false answer. -/
theorem equalFailed {altHi altLo : Word} (linked : Linked p m)
    (room : Room p 65776 1744 0 E.sp) (hold : EvalHold E r)
    (first : readLE m (E.sp + 336#64) 8 = altLo) (last : readLE m (E.sp + 344#64) 8 = altHi)
    (zero : r 8 = 0) (some : E.err ≠ 0) (write : DataAccess p.writable E.err 4) :
    CheckedArrives p ⟨evalEntry + 15818, r, m⟩ (FailedAt r altHi altLo (storeLE 4 m E.err 11)) := by
  obtain ⟨r2, -, -, -, -, r19, -⟩ := hold.all
  have null : (E.err == 0#64) = false := by simpa using some
  refine enterPiece .last 0 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 3 code ex room [r2, r19, first, last, null, bne]
  exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply], rfl, rfl, zero, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreEval
