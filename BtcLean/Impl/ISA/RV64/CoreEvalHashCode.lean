import BtcLean.Impl.ISA.Core.HashKind
import BtcLean.Impl.ISA.RV64.CoreEvalDigest
import BtcLean.Impl.ISA.RV64.CoreEvalDupCode
import BtcLean.Impl.ISA.RV64.CoreEvalEqualCode

/-!
  # The code of the hash opcodes on RV64

  The five hash opcodes share one handler. It builds a vector of twenty or
  32 bytes in the frame and jumps to the code of the digest. After that it
  removes the top element and pushes a copy of the vector.

  Checked claims:
  * The machine steps outside the digests, up to the push of the copy.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {E : EvalCall} {out b head : Word} {r : Nat → Word}
  {n count w : Nat}

/-- Run another part of the code. -/
theorem andThen {s : State} {P Q : State → Prop} (h : CheckedArrives p s P)
    (more : ∀ t, P t → CheckedArrives p t Q) : CheckedArrives p s Q := by
  obtain ⟨t, first, mid⟩ := h
  obtain ⟨u, path, done⟩ := more t mid
  exact ⟨u, first.trans path, done⟩

/-- The opcode determines the size of the result. -/
private theorem hashSize (k : HashKind) (linked : Linked p m) (hold : EvalHold E r)
    (r11 : r 11 = word k.byte) (read : Span p.readable E.vec 24) (even : E.vec.toNat % 8 = 0)
    (first : readLE m E.vec 8 = out) (last : readLE m (E.vec + 8#64) 8 = head + 24#64)
    (at_ : head = out + word (24 * count)) (small : count ≤ 8000511) :
    CheckedArrives p ⟨evalEntry + 1630, r, m⟩ fun t => t.pc = evalEntry + 1692 ∧ t.mem = m ∧
      EvalHold E t.regs ∧ Regs [(8, word k.width), (20, head), (25, word k.width)] t.regs := by
  obtain ⟨r2, r3, r4, r9, -⟩ := hold.all
  have v8 := field_access read even 8#64 8 (by decide) (by decide)
  have v0 := first_access read even 8 (by decide) (by decide)
  obtain ⟨some, long, -⟩ := end_differs at_ small
  have place : out + (head + (24#64 + (-out + 18446744073709551592#64))) = head := by bv_omega
  have done {t : State} (pc : t.pc = evalEntry + 1692) (mem : t.mem = m)
      (r8 : t.regs 8 = word k.width) (r20 : t.regs 20 = head) (r25 : t.regs 25 = word k.width)
      (kept : ∀ j ∈ evalKept, t.regs j = r j) : t.pc = evalEntry + 1692 ∧ t.mem = m ∧
      EvalHold E t.regs ∧ Regs [(8, word k.width), (20, head), (25, word k.width)] t.regs :=
    ⟨pc, mem, hold.keep kept, by simp [Regs, r8, r20, r25]⟩
  refine enterPiece .hash 0 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  cases k <;> simp only [HashKind.byte] at r11
  case ripemd160 =>
    have one : BitVec.signExtend 64 (BitVec.truncate 32 (word 0xa6 + 18446744073709551450#64)) =
      0#64 := by decide
    have over : (1 < 0) = False := by decide
    rv_steps 4 code ex linked [r9, r11, first, last, some, long, one, over, bne, decide_true]
    refine enterPiece .mid 0 linked (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    rv_steps 1 code ex linked []
    exact ⟨_, .refl, done (by dsimp only; decide) rfl rfl (by simp [put_apply, place]) rfl
      (by simp [evalKept, put_apply])⟩
  case sha1 =>
    have one : BitVec.signExtend 64 (BitVec.truncate 32 (word 0xa7 + 18446744073709551450#64)) =
      1#64 := by decide
    have over : (1 < 1) = False := by decide
    rv_steps 4 code ex linked [r9, r11, first, last, some, long, one, over, bne, decide_true]
    refine enterPiece .mid 0 linked (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    rv_steps 1 code ex linked []
    exact ⟨_, .refl, done (by dsimp only; decide) rfl rfl (by simp [put_apply, place]) rfl
      (by simp [evalKept, put_apply])⟩
  case hash160 =>
    have one : BitVec.signExtend 64 (BitVec.truncate 32 (word 0xa9 + 18446744073709551450#64)) =
      3#64 := by decide
    have over : (1 < 3) = True := by decide
    have same : (word 0xa9 == 169#64) = true := by decide
    rv_steps 5 code ex linked [r9, r11, first, last, some, long, one, over, same, bne, decide_true]
    refine enterPiece .mid 0 linked (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    rv_steps 1 code ex linked []
    exact ⟨_, .refl, done (by dsimp only; decide) rfl rfl (by simp [put_apply, place]) rfl
      (by simp [evalKept, put_apply])⟩
  case sha256 =>
    have one : BitVec.signExtend 64 (BitVec.truncate 32 (word 0xa8 + 18446744073709551450#64)) =
      2#64 := by decide
    have over : (1 < 2) = True := by decide
    have same : (word 0xa8 == 169#64) = false := by decide
    rv_steps 4 code ex linked [r9, r11, first, last, some, long, one, over, same, bne, decide_true]
    exact ⟨_, .refl, done (by dsimp only; decide) rfl rfl (by simp [put_apply, place]) rfl
      (by simp [evalKept, put_apply])⟩
  case hash256 =>
    have one : BitVec.signExtend 64 (BitVec.truncate 32 (word 0xaa + 18446744073709551450#64)) =
      4#64 := by decide
    have over : (1 < 4) = True := by decide
    have same : (word 0xaa == 169#64) = false := by decide
    rv_steps 4 code ex linked [r9, r11, first, last, some, long, one, over, same, bne, decide_true]
    exact ⟨_, .refl, done (by dsimp only; decide) rfl rfl (by simp [put_apply, place]) rfl
      (by simp [evalKept, put_apply])⟩

/-- The result gets a block. -/
private theorem hashRequest (linked : Linked p m) (room : Room p 65776 1744 0 E.sp)
    (hold : EvalHold E r) (regs : Regs [(8, word w), (20, head), (25, word w)] r) :
    CheckedArrives p ⟨evalEntry + 1692, r, m⟩ fun t =>
      Changes (spots E.sp [(816#64, 24)]) m t.mem ∧
      Calling E.sp t.regs t.mem (HeapService.new).base (evalEntry + 1714) t ∧ EvalHold E t.regs ∧
      Regs [(8, word w), (20, head), (25, word w)] t.regs ∧ t.regs 10 = word w := by
  obtain ⟨r2, -⟩ := hold.all
  simp only [Regs, List.forall_mem_cons] at regs
  obtain ⟨r8, r20, r25, -⟩ := regs
  refine enterPiece .hash 62 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 4 code ex room [r2, r8]
  refine ⟨_, .refl, ?_, ⟨by dsimp only [HeapService.base]; decide, rfl, rfl, r2, fun _ _ => rfl⟩,
    hold.keep (by simp [evalKept, put_apply]), by simp [Regs, put_apply, r8, r20, r25], rfl⟩
  repeat first
    | with_reducible exact Changes.refl
    | with_reducible refine X86.StackReads.spot ?_ _ (by decide)

/-- The top element is found, and the result gets a block. -/
theorem hashEnter (k : HashKind) (linked : Linked p m) (room : Room p 65776 1744 0 E.sp)
    (hold : EvalHold E r) (r11 : r 11 = word k.byte) (read : Span p.readable E.vec 24)
    (even : E.vec.toNat % 8 = 0) (first : readLE m E.vec 8 = out)
    (last : readLE m (E.vec + 8#64) 8 = head + 24#64) (at_ : head = out + word (24 * count))
    (small : count ≤ 8000511) :
    CheckedArrives p ⟨evalEntry + 1630, r, m⟩ fun t =>
      Changes (spots E.sp [(816#64, 24)]) m t.mem ∧
      Calling E.sp t.regs t.mem (HeapService.new).base (evalEntry + 1714) t ∧ EvalHold E t.regs ∧
      Regs [(8, word k.width), (20, head), (25, word k.width)] t.regs ∧
      t.regs 10 = word k.width := by
  refine andThen (hashSize k linked hold r11 read even first last at_ small) ?_
  rintro ⟨pc, r', m'⟩ ⟨pcE, same, hold', regs⟩
  dsimp only at *
  subst pcE same
  exact hashRequest linked room hold' regs

/-- The new block is recorded, and memset is called. -/
theorem hashClear (wide : w = 20 ∨ w = 32) (linked : Linked p m)
    (room : Room p 65776 1744 0 E.sp) (hold : EvalHold E r)
    (regs : Regs [(8, word w), (20, head), (25, word w)] r) (r10 : r 10 = b)
    (write : Span p.writable b w) :
    CheckedArrives p ⟨evalEntry + 1714, r, m⟩ fun t =>
      Changes ((b, w) :: spots E.sp [(816#64, 24)]) m t.mem ∧
      Calling E.sp t.regs t.mem coreRV64MemsetPLTBase (evalEntry + 1746) t ∧ EvalHold E t.regs ∧
      Regs [(8, b + word w), (20, head)] t.regs ∧ t.regs 10 = b + 1#64 ∧ t.regs 11 = 0 ∧
      t.regs 12 = word (w - 1) ∧
      readLE t.mem (E.sp + 816#64) 8 = b ∧ readLE t.mem (E.sp + 832#64) 8 = b + word w := by
  obtain ⟨r2, -⟩ := hold.all
  simp only [Regs, List.forall_mem_cons] at regs
  obtain ⟨r8, r20, r25, -⟩ := regs
  have byte : DataAccess p.writable b 1 :=
    ⟨Nat.mod_one _, by simpa using write.field 0 1 (by omega)⟩
  have rest : word w + 18446744073709551615#64 = word (w - 1) := by
    rcases wide with rfl | rfl <;> decide
  refine enterPiece .hash 84 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 4 code ex room [r2, r8, r25, r10, BitVec.add_comm (word w) b]
  refine ⟨_, .refl, ?_, ⟨by dsimp only; decide, rfl, rfl, r2, fun _ _ => rfl⟩,
    hold.keep (by simp [evalKept, put_apply]), by simp [Regs, put_apply, r20],
    rfl, rfl, rest, ?_, X86.StackReads.eight _ _ _⟩
  · refine ((Changes.store (off := 0) List.mem_cons_self (by omega) (BitVec.add_zero _).symm _ _
      ).trans (.store (off := 0) (List.mem_cons_of_mem _ (List.mem_singleton_self _)) (by decide)
        (BitVec.add_zero _).symm _ _)).trans (.store (off := 16)
          (List.mem_cons_of_mem _ (List.mem_singleton_self _)) (by decide) ?_ _ _)
    change _ = E.sp + 816#64 + 16#64
    rw [BitVec.add_assoc]
    rfl
  · exact (X86.StackReads.skip _ _ (by decide)).trans (X86.StackReads.eight _ _ _)

/-- The block is cleared, and the handler goes to the code of the digest. -/
theorem hashSelect (k : HashKind) (linked : Linked p m) (room : Room p 65776 1744 0 E.sp)
    (hold : EvalHold E r) (r8 : r 8 = b) (r20 : r 20 = head)
    (opcode : readLE m (E.sp + 204#64) 4 = word k.byte) :
    CheckedArrives p ⟨evalEntry + 1746, r, m⟩ fun t =>
      t.mem = storeLE 8 m (E.sp + 824#64) b ∧ EvalSite E (evalEntry + word (digestPlace k)) t ∧
      t.regs 20 = head := by
  obtain ⟨r2, -⟩ := hold.all
  refine enterPiece .hash 116 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  cases k <;> simp only [HashKind.byte] at opcode
  case ripemd160 =>
    have signed : BitVec.signExtend 64 (BitVec.truncate 32 (word 0xa6)) = word 0xa6 := by decide
    rv_steps 3 code ex room [r2, r8, opcode, signed, bne,
      show (word 0xa6 == 166#64) = true by decide]
    exact ⟨_, .refl, rfl, ⟨by dsimp only; decide, hold.keep (by simp [evalKept, put_apply])⟩, r20⟩
  case sha1 =>
    have signed : BitVec.signExtend 64 (BitVec.truncate 32 (word 0xa7)) = word 0xa7 := by decide
    rv_steps 4 code ex room [r2, r8, opcode, signed, bne,
      show (word 0xa7 == 166#64) = false by decide, show (word 0xa7 == 167#64) = true by decide]
    exact ⟨_, .refl, rfl, ⟨by dsimp only; decide, hold.keep (by simp [evalKept, put_apply])⟩, r20⟩
  case sha256 =>
    have signed : BitVec.signExtend 64 (BitVec.truncate 32 (word 0xa8)) = word 0xa8 := by decide
    rv_steps 5 code ex room [r2, r8, opcode, signed, bne,
      show (word 0xa8 == 166#64) = false by decide, show (word 0xa8 == 167#64) = false by decide,
      show (word 0xa8 == 168#64) = true by decide]
    exact ⟨_, .refl, rfl, ⟨by dsimp only; decide, hold.keep (by simp [evalKept, put_apply])⟩, r20⟩
  case hash160 =>
    have signed : BitVec.signExtend 64 (BitVec.truncate 32 (word 0xa9)) = word 0xa9 := by decide
    rv_steps 6 code ex room [r2, r8, opcode, signed, bne,
      show (word 0xa9 == 166#64) = false by decide, show (word 0xa9 == 167#64) = false by decide,
      show (word 0xa9 == 168#64) = false by decide, show (word 0xa9 == 169#64) = true by decide]
    exact ⟨_, .refl, rfl, ⟨by dsimp only; decide, hold.keep (by simp [evalKept, put_apply])⟩, r20⟩
  case hash256 =>
    have signed : BitVec.signExtend 64 (BitVec.truncate 32 (word 0xaa)) = word 0xaa := by decide
    rv_steps 7 code ex room [r2, r8, opcode, signed, bne,
      show (word 0xaa == 166#64) = false by decide, show (word 0xaa == 167#64) = false by decide,
      show (word 0xaa == 168#64) = false by decide, show (word 0xaa == 169#64) = false by decide,
      show (word 0xaa == 170#64) = true by decide]
    exact ⟨_, .refl, rfl, ⟨by dsimp only; decide, hold.keep (by simp [evalKept, put_apply])⟩, r20⟩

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
