import BtcLean.Impl.ISA.RV64.CoreEvalAppendCode
import BtcLean.Impl.ISA.RV64.CoreEvalEqualCode
import BtcLean.Impl.ISA.RV64.CoreHelperRequest

/-!
  # The code of CHECKSIG on RV64

  Checked claims:
  * `checkEnter`: the code calls EvalChecksig with the two operands and the
    script after the last OP_CODESEPARATOR.
  * The other theorems describe the machine steps after this call.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {E : EvalCall} {out a b head : Word} {r : Nat → Word}
  {n c count : Nat}

/-- The slots that the call writes: two arguments and the result byte. -/
def checkSlots : List (Word × Nat) := [(0#64, 16), (202#64, 1)]

/-- The arguments of EvalChecksig are loaded. -/
theorem checkEnter (linked : Linked p m) (room : Room p 65776 1744 0 E.sp) (hold : EvalHold E r)
    (cells : Cells m E.sp E.cells) (r20 : r 20 = third) (r6 : r 6 = out)
    (r15 : r 15 = word (24 * (count + 2)))
    (at_ : head = out + word (24 * count)) (small : count ≤ 8000000) :
    CheckedArrives p ⟨evalEntry + 7310, r, m⟩ fun t =>
      Changes (spots E.sp checkSlots) m t.mem ∧ EvalHold E t.regs ∧ t.regs 20 = third ∧
      t.pc = helperEntry ∧ t.regs 1 = evalEntry + 7352 ∧ t.regs 10 = head ∧
      t.regs 11 = head + 24#64 ∧ t.regs 12 = E.codeStart ∧ t.regs 13 = E.stop ∧
      t.regs 15 = E.flags ∧ t.regs 16 = E.checker ∧ t.regs 17 = E.version ∧
      readLE t.mem E.sp 8 = E.err ∧ readLE t.mem (E.sp + 8#64) 8 = E.sp + 202#64 := by
  obtain ⟨r2, r3, r4, r9, r18, r19, r21, r22, r23, r24, r27⟩ := hold.all
  obtain ⟨total, back, -⟩ := two_operands at_ small
  have cell (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ E.cells) :
      readLE m (E.sp + o) i = w := cells _ mem
  have c48 := cell 48#64 8 E.codeStart (by simp [EvalCall.cells])
  have c56 := cell 56#64 8 E.flags (by simp [EvalCall.cells])
  have c88 := cell 88#64 8 E.checker (by simp [EvalCall.cells])
  have c80 := cell 80#64 8 E.exec (by simp [EvalCall.cells])
  refine enterPiece .check 0 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 4 code ex room [r2, r9, r19, r21, r27, r6, r15, c48, c56, c88, c80]
  have h24 : word (24 * (count + 2)) + (18446744073709551592#64 + out) = head + 24#64 := by
    bv_omega
  have h48 : word (24 * (count + 2)) + (18446744073709551568#64 + out) = head := by bv_omega
  refine ⟨_, .refl, ?_, hold.keep (by simp [evalKept, put_apply]), r20, by dsimp only; decide, rfl,
    h48, h24, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  rotate_left
  · exact (X86.StackReads.topSkips _ (by decide)).trans (X86.StackReads.eight _ _ _)
  · refine (X86.StackReads.skip _ _ (by decide)).trans ?_
    exact (X86.StackReads.skipTop _ (by decide)).trans (X86.StackReads.eight _ _ _)
  exact ((Changes.store (off := 8) List.mem_cons_self (by decide)
    (by rw [BitVec.add_zero]) _ _).trans (.store (off := 0) List.mem_cons_self (by decide)
      (by rw [BitVec.add_zero, BitVec.add_zero]) _ _)).trans (.store (off := 0)
        (List.mem_cons_of_mem _ (List.mem_singleton_self _)) (by decide)
        (BitVec.add_zero _).symm _ _)

/-- EvalChecksig has returned. The script fails if it rejects the encoding of
the signature. -/
theorem checkReturned {returned : Bool} {altHi altLo : Word} (linked : Linked p m)
    (room : Room p 65776 1744 0 E.sp) (hold : EvalHold E r)
    (answer : r 10 = if returned then 1 else 0)
    (first : readLE m (E.sp + 336#64) 8 = altLo) (last : readLE m (E.sp + 344#64) 8 = altHi) :
    CheckedArrives p ⟨evalEntry + 7352, r, m⟩ fun t =>
      if returned then t.pc = evalEntry + 7360 ∧ EvalHold E t.regs ∧ t.regs 20 = r 20 ∧ t.mem = m
      else FailedAt r altHi altLo m t := by
  obtain ⟨r2, -⟩ := hold.all
  refine enterPiece .check 42 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  cases returned
  · simp only [Bool.false_eq_true, ↓reduceIte] at answer ⊢
    rv_steps 2 code ex room [r2, answer, first, last, bne, beq_self_eq_true]
    refine enterPiece .tail 0 linked (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    rv_steps 1 code ex room [r2, first, last]
    exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply], rfl, rfl, rfl, rfl⟩
  · simp only [↓reduceIte] at answer ⊢
    have some : ((1#64 : Word) == 0#64) = false := by decide
    rv_steps 1 code ex room [r2, answer]
    rv_norm [some, bne]
    exact ⟨_, .refl, by dsimp only; decide, hold.keep (by simp [evalKept, put_apply]), rfl, rfl⟩

/-- The key is removed. Its header is at `q`. -/
theorem checkFirst {q : Word} (linked : Linked p m) (hold : EvalHold E r)
    (differ : (q + 24#64 == out) = false) (r20 : r 20 = third)
    (first : readLE m E.vec 8 = out) (last : readLE m (E.vec + 8#64) 8 = q + 24#64)
    (read : Span p.readable E.vec 24) (write : Span p.writable E.vec 24)
    (even : E.vec.toNat % 8 = 0)
    (source : Span p.readable q 24) (headEven : q.toNat % 8 = 0) (apart : Apart (E.vec, 24) (q, 24))
    (begin_ : readLE m q 8 = b) (stop : readLE m (q + 16#64) 8 = b + word c) :
    CheckedArrives p ⟨evalEntry + 7360, r, m⟩ fun t =>
      t.mem = storeLE 8 m (E.vec + 8#64) q ∧ EvalHold E t.regs ∧ Regs [(20, third)] t.regs ∧
      if b = 0 then t.pc = evalEntry + 7402 ∧ t.regs 15 = q ∧ t.regs 13 = out
      else t.pc = (HeapService.delete).base ∧ t.regs 1 = evalEntry + 7398 ∧ t.regs 10 = b ∧
        t.regs 11 = word c := by
  obtain ⟨r2, r3, r4, r9, -⟩ := hold.all
  have v8 := field_access read even 8#64 8 (by decide) (by decide)
  have v0 := first_access read even 8 (by decide) (by decide)
  have x8 := field_access write even 8#64 8 (by decide) (by decide)
  obtain ⟨t0, t16, stop'⟩ := header_reads source headEven apart stop q
  have other : (out == q + 24#64) = false := (BEq.comm).trans differ
  refine enterPiece .check 50 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 3 code ex linked [r9, first, last, begin_, other, bne]
  by_cases none : b = 0#64
  · rv_norm [none, beq_self_eq_true]
    exact ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]),
      by simp [Regs, put_apply, r20], by dsimp only; decide, rfl, rfl⟩
  · have null : (b == 0#64) = false := by simpa using none
    rv_norm [null]
    rv_steps 1 code ex linked [stop', X86.Counts.distance, X86.Counts.span]
    refine ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]),
      by simp [Regs, put_apply, r20], ?_⟩
    rw [ite_eq_right none]
    exact ⟨by dsimp only [HeapService.base]; decide, rfl, rfl, rfl⟩

/-- After a release the ends of the stack are read again. -/
theorem checkBetween (linked : Linked p m) (hold : EvalHold E r)
    (read : Span p.readable E.vec 24) (even : E.vec.toNat % 8 = 0) :
    CheckedArrives p ⟨evalEntry + 7398, r, m⟩ fun t => t.pc = evalEntry + 7402 ∧ t.mem = m ∧
      (∀ j, j ≠ 13 → j ≠ 15 → t.regs j = r j) ∧ t.regs 13 = readLE m E.vec 8 ∧
      t.regs 15 = readLE m (E.vec + 8#64) 8 := by
  have r9 := hold.all.2.2.2.1
  have v8 := field_access read even 8#64 8 (by decide) (by decide)
  have v0 := first_access read even 8 (by decide) (by decide)
  refine enterPiece .check 88 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r9] 92
  exact ⟨_, .refl, by dsimp only; decide, rfl, by simp +contextual [put_apply], rfl, rfl⟩

/-- The signature is removed. -/
theorem checkSecond {q : Word} (linked : Linked p m) (hold : EvalHold E r)
    (differ : (q + 24#64 == out) = false) (r20 : r 20 = third)
    (r13 : r 13 = out) (r15 : r 15 = q + 24#64)
    (write : Span p.writable E.vec 24) (even : E.vec.toNat % 8 = 0)
    (source : Span p.readable q 24) (headEven : q.toNat % 8 = 0) (apart : Apart (E.vec, 24) (q, 24))
    (begin_ : readLE m q 8 = b) (stop : readLE m (q + 16#64) 8 = b + word c) :
    CheckedArrives p ⟨evalEntry + 7402, r, m⟩ fun t =>
      t.mem = storeLE 8 m (E.vec + 8#64) q ∧ EvalHold E t.regs ∧ Regs [(20, third)] t.regs ∧
      if b = 0 then t.pc = evalEntry + 7442 ∧ t.regs 25 = q
      else t.pc = (HeapService.delete).base ∧ t.regs 1 = evalEntry + 7438 ∧ t.regs 10 = b ∧
        t.regs 11 = word c := by
  obtain ⟨r2, r3, r4, r9, -⟩ := hold.all
  have x8 := field_access write even 8#64 8 (by decide) (by decide)
  obtain ⟨t0, t16, stop'⟩ := header_reads source headEven apart stop q
  have other : (out == q + 24#64) = false := (BEq.comm).trans differ
  refine enterPiece .check 92 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 3 code ex linked [r9, r13, r15, begin_, other, bne]
  by_cases none : b = 0#64
  · rv_norm [none, beq_self_eq_true]
    exact ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]),
      by simp [Regs, put_apply, r20], by dsimp only; decide, rfl⟩
  · have null : (b == 0#64) = false := by simpa using none
    rv_norm [null]
    rv_steps 1 code ex linked [r15, stop', X86.Counts.distance, X86.Counts.span]
    refine ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]),
      by simp [Regs, put_apply, r20], ?_⟩
    rw [ite_eq_right none]
    exact ⟨by dsimp only [HeapService.base]; decide, rfl, rfl, rfl⟩

/-- After its release the end of the stack is read again. -/
theorem checkRemoved (linked : Linked p m) (hold : EvalHold E r)
    (read : Span p.readable E.vec 24) (even : E.vec.toNat % 8 = 0) :
    CheckedArrives p ⟨evalEntry + 7438, r, m⟩ fun t => t.pc = evalEntry + 7442 ∧ t.mem = m ∧
      (∀ j, j ≠ 25 → t.regs j = r j) ∧ t.regs 25 = readLE m (E.vec + 8#64) 8 := by
  have r9 := hold.all.2.2.2.1
  have v8 := field_access read even 8#64 8 (by decide) (by decide)
  refine enterPiece .check 128 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r9] 132
  exact ⟨_, .refl, by dsimp only; decide, rfl, by simp +contextual [put_apply], rfl⟩

/-- The result byte is loaded. -/
theorem checkLoad (linked : Linked p m) (room : Room p 65776 1744 0 E.sp) (hold : EvalHold E r) :
    CheckedArrives p ⟨evalEntry + 7442, r, m⟩ fun t => t.pc = evalEntry + 7446 ∧ t.mem = m ∧
      (∀ j, j ≠ 8 → t.regs j = r j) ∧ t.regs 8 = readLE m (E.sp + 202#64) 1 := by
  have r2 := hold.all.1
  refine enterPiece .check 132 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [r2] 136
  exact ⟨_, .refl, by dsimp only; decide, rfl, by simp +contextual [put_apply], rfl⟩

/-- CHECKSIG is finished. CHECKSIGVERIFY tests its answer. -/
theorem checkEnd {op : Nat} {altHi altLo : Word} (linked : Linked p m)
    (room : Room p 65776 1744 0 E.sp) (hold : EvalHold E r) (named : op = 0xac ∨ op = 0xad)
    (opcode : readLE m (E.sp + 204#64) 4 = word op)
    (first : readLE m (E.sp + 336#64) 8 = altLo) (last : readLE m (E.sp + 344#64) 8 = altHi)
    (some : E.err ≠ 0) (write : DataAccess p.writable E.err 4) :
    CheckedArrives p ⟨evalEntry + 7592, r, m⟩ fun t =>
      if op ≠ 0xac ∧ r 8 = 0 then FailedAt r altHi altLo (storeLE 4 m E.err 13) t
      else t.mem = m ∧ EvalHold E t.regs ∧ t.regs 20 = r 20 ∧
        t.pc = if op = 0xac then evalEntry + 3884 else evalEntry + 6436 := by
  obtain ⟨r2, -, -, -, -, r19, -⟩ := hold.all
  have null : (E.err == 0#64) = false := by simpa using some
  refine enterPiece .check 282 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rcases named with rfl | rfl
  · have same : (word 0xac == 173#64) = false := by decide
    have signed : BitVec.signExtend 64 (BitVec.truncate 32 (word 0xac)) = word 0xac := by decide
    rv_steps 1 code ex room [r2, opcode, same, signed, bne]
    exact ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]), rfl, by dsimp only; decide⟩
  · have same : (word 0xad == 173#64) = true := by decide
    have signed : BitVec.signExtend 64 (BitVec.truncate 32 (word 0xad)) = word 0xad := by decide
    rv_steps 1 code ex room [r2, opcode, same, signed, bne]
    by_cases zero : r 8 = 0#64
    · rv_steps 4 code ex room [r2, r19, first, last, null, zero, bne, beq_self_eq_true]
      exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply], rfl, rfl, zero, rfl⟩
    · have some : (r 8 == 0#64) = false := by simpa using zero
      rv_steps 1 code ex room [some, bne]
      refine ⟨_, .refl, ?_⟩
      dsimp only
      rw [ite_eq_right zero]
      exact ⟨rfl, hold.keep (by simp [evalKept, put_apply]), rfl, by decide⟩

end BtcLean.Impl.ISA.RV64.CoreEval
