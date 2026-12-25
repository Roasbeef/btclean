import BtcLean.Impl.ISA.RV64.CoreEvalDupCode
import BtcLean.Impl.ISA.RV64.CoreEvalEqualCode
import BtcLean.Impl.ISA.RV64.CoreRipemdLibrary

/-!
  # The code of HASH160 on RV64

  The handler builds a vector of 20 bytes in the frame, writes the digest
  to it, removes the top element and pushes a copy of the vector.

  Checked claims:
  * The machine steps between the calls, up to the push of the copy.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open StackBlock (spots)
open X86 (StackReads.foreign)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {E : EvalCall} {out a b head : Word} {r : Nat → Word}
  {n count : Nat}

/-- Show that stores to the header in the frame change only this header. -/
local macro "hash_spots" : tactic => `(tactic| (
  repeat first
    | with_reducible exact Changes.refl
    | with_reducible refine X86.StackReads.spot ?_ _ (by decide)))

/-- The top element is found, and a block for the digest is requested. -/
theorem hashEnter (linked : Linked p m) (room : Room p 65776 1744 0 E.sp) (hold : EvalHold E r)
    (r11 : r 11 = word 0xa9) (read : Span p.readable E.vec 24) (even : E.vec.toNat % 8 = 0)
    (first : readLE m E.vec 8 = out) (last : readLE m (E.vec + 8#64) 8 = head + 24#64)
    (at_ : head = out + word (24 * count)) (small : count ≤ 2047) :
    CheckedArrives p ⟨evalEntry + 1630, r, m⟩ fun t =>
      Changes (spots E.sp [(816#64, 24)]) m t.mem ∧ EvalHold E t.regs ∧
      Regs [(8, 20#64), (20, head), (25, 20#64)] t.regs ∧ t.pc = (HeapService.new).base ∧
      t.regs 1 = evalEntry + 1714 ∧ t.regs 10 = word 20 := by
  obtain ⟨r2, r3, r4, r9, -⟩ := hold.all
  have v8 := field_access read even 8#64 8 (by decide) (by decide)
  have v0 := first_access read even 8 (by decide) (by decide)
  obtain ⟨some, long, -⟩ := end_differs at_ small
  have one : BitVec.signExtend 64 (BitVec.truncate 32 (word 0xa9 + 18446744073709551450#64)) =
    3#64 := by decide
  have same : (word 0xa9 == 169#64) = true := by decide
  refine enterPiece .hash 0 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  have over : (1 < 3) = True := by decide
  rv_steps 5 code ex room [r2, r9, r11, first, last, some, long, one, same, over, bne, decide_true]
  refine enterPiece .mid 0 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [r2]
  refine enterPiece .hash 62 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 4 code ex room [r2]
  have place : out + (head + (24#64 + (-out + 18446744073709551592#64))) = head := by bv_omega
  exact ⟨_, .refl, by hash_spots, hold.keep (by simp [evalKept, put_apply]),
    by simp [Regs, put_apply, place], by dsimp only [HeapService.base]; decide, rfl, rfl⟩

/-- The new block is recorded, and memset is called. -/
theorem hashClear (linked : Linked p m) (room : Room p 65776 1744 0 E.sp) (hold : EvalHold E r)
    (r8 : r 8 = 20#64) (r20 : r 20 = head) (r25 : r 25 = 20#64) (r10 : r 10 = b)
    (write : Span p.writable b 20) :
    CheckedArrives p ⟨evalEntry + 1714, r, m⟩ fun t =>
      Changes ((b, 20) :: spots E.sp [(816#64, 24)]) m t.mem ∧ EvalHold E t.regs ∧
      Regs [(8, b + 20#64), (20, head)] t.regs ∧ t.pc = coreRV64MemsetPLTBase ∧
      t.regs 1 = evalEntry + 1746 ∧ t.regs 10 = b + 1#64 ∧ t.regs 11 = 0 ∧ t.regs 12 = word 19 ∧
      readLE t.mem (E.sp + 816#64) 8 = b ∧ readLE t.mem (E.sp + 832#64) 8 = b + 20#64 := by
  obtain ⟨r2, -⟩ := hold.all
  have byte : DataAccess p.writable b 1 :=
    ⟨Nat.mod_one _, by simpa using write.field 0 1 (by decide)⟩
  refine enterPiece .hash 84 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 4 code ex room [r2, r8, r25, r10, BitVec.add_comm 20#64 b]
  refine ⟨_, .refl, ?_, hold.keep (by simp [evalKept, put_apply]), by simp [Regs, put_apply, r20],
    by dsimp only; decide, rfl, rfl, rfl, rfl, ?_, X86.StackReads.eight _ _ _⟩
  · refine ((Changes.store (off := 0) List.mem_cons_self (by decide) (BitVec.add_zero _).symm _ _
      ).trans (.store (off := 0) (List.mem_cons_of_mem _ (List.mem_singleton_self _)) (by decide)
        (BitVec.add_zero _).symm _ _)).trans (.store (off := 16)
          (List.mem_cons_of_mem _ (List.mem_singleton_self _)) (by decide) ?_ _ _)
    change _ = E.sp + 816#64 + 16#64
    rw [BitVec.add_assoc]
    rfl
  · exact (X86.StackReads.skip _ _ (by decide)).trans (X86.StackReads.eight _ _ _)

/-- The block is cleared. The SHA-256 context is cleared too, and its
constructor is called. -/
theorem hashStart (linked : Linked p m) (room : Room p 65776 1744 0 E.sp) (hold : EvalHold E r)
    (r8 : r 8 = b + 20#64) (r20 : r 20 = head)
    (opcode : readLE m (E.sp + 204#64) 4 = word 0xa9) :
    CheckedArrives p ⟨evalEntry + 1746, r, m⟩ fun t =>
      Changes (spots E.sp [(824#64, 8), (1352#64, 104)]) m t.mem ∧ EvalHold E t.regs ∧
      Regs [(8, E.sp + 1352#64), (20, head)] t.regs ∧ t.pc = coreRV64Sha256CtorBase ∧
      t.regs 1 = evalEntry + 13000 ∧ t.regs 10 = E.sp + 1352#64 ∧
      readLE t.mem (E.sp + 824#64) 8 = b + 20#64 := by
  obtain ⟨r2, -⟩ := hold.all
  have signed : BitVec.signExtend 64 (BitVec.truncate 32 (word 0xa9)) = word 0xa9 := by decide
  have t1 : (word 0xa9 == 166#64) = false := by decide
  have t2 : (word 0xa9 == 167#64) = false := by decide
  have t3 : (word 0xa9 == 168#64) = false := by decide
  have t4 : (word 0xa9 == 169#64) = true := by decide
  refine enterPiece .hash 116 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 6 code ex room [r2, r8, opcode, signed, t1, t2, t3, t4, bne]
  refine enterPiece .late 214 (linked.changes (rs := spots E.sp [(824#64, 8)])
    (.store (off := 0) List.mem_cons_self (by decide) (BitVec.add_zero _).symm _ _)
    (List.forall_mem_singleton.mpr (room.own 824#64 8 (by decide)))) (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 14 code ex room [r2]
  refine ⟨_, .refl, by hash_spots, hold.keep (by simp [evalKept, put_apply]),
    by simp [Regs, put_apply, r20], by dsimp only; decide, rfl, rfl, ?_⟩
  repeat with_reducible refine (X86.StackReads.skip _ _ (by decide)).trans ?_
  exact X86.StackReads.eight _ _ _

/-- The top element goes to CSHA256::Write. -/
theorem hashWrite (linked : Linked p m) (hold : EvalHold E r) (r8 : r 8 = a) (r20 : r 20 = head)
    (source : Span p.readable head 24) (headEven : head.toNat % 8 = 0)
    (begin_ : readLE m head 8 = b) (end_ : readLE m (head + 8#64) 8 = b + word n) :
    CheckedArrives p ⟨evalEntry + 13000, r, m⟩ fun t => t.mem = m ∧ EvalHold E t.regs ∧
      t.regs 8 = a ∧ t.pc = coreRV64Sha256WriteBase ∧ t.regs 1 = evalEntry + 13016 ∧
      t.regs 10 = a ∧ t.regs 11 = b ∧ t.regs 12 = word n := by
  have s8 := field_access source headEven 8#64 8 (by decide) (by decide)
  have s0 := first_access source headEven 8 (by decide) (by decide)
  refine enterPiece .late 276 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r8, r20, begin_, end_, X86.Counts.distance, X86.Counts.span]
  exact ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]), r8, by dsimp only; decide, rfl,
    rfl, rfl, rfl⟩

/-- The size of the vector is checked, and the digest is requested. -/
theorem hashFinalize (linked : Linked p m) (room : Room p 65776 1744 0 E.sp) (hold : EvalHold E r)
    (r8 : r 8 = a) (first : readLE m (E.sp + 816#64) 8 = b)
    (last : readLE m (E.sp + 824#64) 8 = b + 20#64) :
    CheckedArrives p ⟨evalEntry + 13016, r, m⟩ fun t => t.mem = m ∧ EvalHold E t.regs ∧
      Regs [(20, E.sp + 1560#64), (25, b)] t.regs ∧ t.pc = coreRV64Sha256FinalizeBase ∧
      t.regs 1 = evalEntry + 13042 ∧ t.regs 10 = a ∧ t.regs 11 = E.sp + 1560#64 := by
  obtain ⟨r2, -⟩ := hold.all
  refine enterPiece .late 292 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 2 code ex room [r2, r8, first, last, bne, beq_self_eq_true]
  exact ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]), by simp [Regs, put_apply],
    by dsimp only; decide, rfl, rfl, rfl⟩

/-- The RIPEMD-160 constructor is called. -/
theorem hashSecond (linked : Linked p m) (hold : EvalHold E r) :
    CheckedArrives p ⟨evalEntry + 13042, r, m⟩ fun t => t.mem = m ∧ EvalHold E t.regs ∧
      Regs [(8, E.sp + 1152#64), (20, r 20), (25, r 25)] t.regs ∧
      t.pc = coreRV64Ripemd160CtorBase ∧ t.regs 1 = evalEntry + 13052 ∧
      t.regs 10 = E.sp + 1152#64 := by
  obtain ⟨r2, -⟩ := hold.all
  refine enterPiece .late 318 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r2]
  exact ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]), by simp [Regs, put_apply],
    by dsimp only; decide, rfl, rfl⟩

/-- The digest goes to CRIPEMD160::Write. -/
theorem hashFeed (linked : Linked p m) (hold : EvalHold E r) :
    CheckedArrives p ⟨evalEntry + 13052, r, m⟩ fun t => t.mem = m ∧ EvalHold E t.regs ∧
      t.regs 25 = r 25 ∧ t.pc = coreRV64Ripemd160WriteBase ∧ t.regs 1 = evalEntry + 13064 ∧
      t.regs 10 = r 8 ∧ t.regs 11 = r 20 ∧ t.regs 12 = 32 := by
  refine enterPiece .late 328 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked []
  exact ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]), rfl, by dsimp only; decide, rfl,
    rfl, rfl, rfl⟩

/-- The result goes to the block of the vector. -/
theorem hashLast (linked : Linked p m) (hold : EvalHold E r) :
    CheckedArrives p ⟨evalEntry + 13064, r, m⟩ fun t => t.mem = m ∧ EvalHold E t.regs ∧
      t.pc = coreRV64Ripemd160FinalizeBase ∧ t.regs 1 = evalEntry + 13070 ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 25 := by
  refine enterPiece .late 340 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked []
  exact ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]), by dsimp only; decide, rfl,
    rfl, rfl⟩

/-- The hash functions are finished. -/
theorem hashDone (linked : Linked p m) (hold : EvalHold E r) :
    CheckedArrives p ⟨evalEntry + 13070, r, m⟩ fun t => t.mem = m ∧ EvalHold E t.regs ∧
      t.pc = evalEntry + 1812 := by
  refine enterPiece .late 346 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked []
  exact ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]), by dsimp only; decide⟩

/-- The top element is removed. Its header is at `q`. -/
theorem hashPop {q : Word} (linked : Linked p m) (hold : EvalHold E r)
    (differ : (q + 24#64 == out) = false)
    (first : readLE m E.vec 8 = out) (last : readLE m (E.vec + 8#64) 8 = q + 24#64)
    (read : Span p.readable E.vec 24) (write : Span p.writable E.vec 24)
    (even : E.vec.toNat % 8 = 0)
    (source : Span p.readable q 24) (headEven : q.toNat % 8 = 0) (apart : Apart (E.vec, 24) (q, 24))
    (begin_ : readLE m q 8 = b) (stop : readLE m (q + 16#64) 8 = b + word n) :
    CheckedArrives p ⟨evalEntry + 1812, r, m⟩ fun t =>
      t.mem = storeLE 8 m (E.vec + 8#64) q ∧ EvalHold E t.regs ∧
      if b = 0 then t.pc = evalEntry + 1852 ∧ t.regs 8 = q
      else t.pc = (HeapService.delete).base ∧ t.regs 1 = evalEntry + 1850 ∧ t.regs 10 = b ∧
        t.regs 11 = word n := by
  obtain ⟨r2, r3, r4, r9, -⟩ := hold.all
  have v8 := field_access read even 8#64 8 (by decide) (by decide)
  have v0 := first_access read even 8 (by decide) (by decide)
  have x8 := field_access write even 8#64 8 (by decide) (by decide)
  obtain ⟨t0, t16, stop'⟩ := header_reads source headEven apart stop q
  have other : (out == q + 24#64) = false := (BEq.comm).trans differ
  refine enterPiece .hash 182 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 3 code ex linked [r9, first, last, begin_, other, bne]
  by_cases none : b = 0#64
  · rv_norm [none, beq_self_eq_true]
    exact ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]), by dsimp only; decide, rfl⟩
  · have null : (b == 0#64) = false := by simpa using none
    rv_norm [null]
    rv_steps 1 code ex linked [stop', X86.Counts.distance, X86.Counts.span]
    refine ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]), ?_⟩
    rw [ite_eq_right none]
    exact ⟨by dsimp only [HeapService.base]; decide, rfl, rfl, rfl⟩

/-- After its release the end of the stack is read again. -/
theorem hashPopped (linked : Linked p m) (hold : EvalHold E r)
    (read : Span p.readable E.vec 24) (even : E.vec.toNat % 8 = 0) :
    CheckedArrives p ⟨evalEntry + 1850, r, m⟩ fun t => t.pc = evalEntry + 1852 ∧ t.mem = m ∧
      EvalHold E t.regs ∧ t.regs 8 = readLE m (E.vec + 8#64) 8 := by
  have r9 := hold.all.2.2.2.1
  have v8 := field_access read even 8#64 8 (by decide) (by decide)
  refine enterPiece .hash 220 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r9] 222
  exact ⟨_, .refl, by dsimp only; decide, rfl, hold.keep (by simp [evalKept, put_apply]), rfl⟩

end BtcLean.Impl.ISA.RV64.CoreEval
