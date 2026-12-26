import BtcLean.Impl.ISA.RV64.CoreEvalDupCode
import BtcLean.Impl.ISA.RV64.CoreEvalTests
import BtcLean.Impl.ISA.RV64.CoreEvalWord

/-!
  # Two operands on the script stack on RV64

  EQUAL and CHECKSIG first compute the number of elements and then use the
  last two.

  Checked claims:
  * `two_operands`: the arithmetic of a stack with two operands.
  * `equalFound`, `checkFound`: both handlers reach their body with the
    ends of the stack in registers.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {E : EvalCall} {out head : Word} {r : Nat → Word}
  {count : Nat}

/-- The arithmetic of a stack with two operands. -/
theorem two_operands (at_ : head = out + word (24 * count)) (small : count ≤ 8000000) :
    head + 48#64 = out + word (24 * (count + 2)) ∧
      word (24 * (count + 2)) + out = head + 48#64 ∧
      (word (24 * (count + 2))).sshiftRight 3 * third = word (count + 2) ∧
      24 < (word (24 * (count + 2))).toNat ∧
      ¬(word (count + 2)).toNat ≤ (word (count + 2) + 18446744073709551614#64).toNat ∧
      (head + 48#64 == out) = false := by
  have spread (i : Nat) : out + word (24 * count) + word i = out + word (24 * count + i) := by
    rw [BitVec.add_assoc]
    exact congrArg (out + ·) (X86.Counts.add _ i)
  have total : head + 48#64 = out + word (24 * (count + 2)) := by
    rw [at_]
    exact spread 48
  refine ⟨total, (BitVec.add_comm _ _).trans total.symm, ?_, ?_, ?_, ?_⟩
  · have := Eval.count out (n := count + 2) (by omega)
    rwa [X86.Counts.span] at this
  · rw [X86.Counts.value (by omega)]
    omega
  · have value : (word (count + 2)).toNat = count + 2 := X86.Counts.value (by omega)
    rw [BitVec.toNat_add, value]
    simp
    omega
  · rw [total]
    exact X86.Counts.differ out (by omega) (by omega)

/-- EQUAL has two operands. X8 and the memory are the same. -/
theorem equalFound (linked : Linked p m) (hold : EvalHold E r) (one : r 8 = 1)
    (read : Span p.readable E.vec 24) (even : E.vec.toNat % 8 = 0)
    (ratio : readLE m thirdAt 8 = third) (ratioRead : DataAccess p.readable thirdAt 8)
    (first : readLE m E.vec 8 = out) (last : readLE m (E.vec + 8#64) 8 = head + 48#64)
    (at_ : head = out + word (24 * count)) (small : count ≤ 8000000) :
    CheckedArrives p ⟨evalEntry + 1994, r, m⟩ fun t => t.pc = evalEntry + 6162 ∧ t.mem = m ∧
      EvalHold E t.regs ∧ t.regs 8 = 1 ∧ t.regs 20 = third ∧ t.regs 25 = out ∧
      t.regs 26 = head + 48#64 ∧ t.regs 15 = word (24 * (count + 2)) := by
  obtain ⟨r2, r3, r4, r9, -⟩ := hold.all
  obtain ⟨total, back, size, many, carry, -⟩ := two_operands at_ small
  have v8 := field_access read even 8#64 8 (by decide) (by decide)
  have v0 := first_access read even 8 (by decide) (by decide)
  have at1 : Piece.hash.base + 2797082#64 = thirdAt := by decide
  refine enterPiece .hash 364 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rw [total] at last ⊢
  rv_steps 3 code ex linked [r9, first, last, at1, ratio, size, many, carry,
    X86.Counts.distance, X86.Counts.span]
  exact ⟨_, .refl, by dsimp only; decide, rfl, hold.keep (by simp [evalKept, put_apply]), one, rfl,
    rfl, rfl, rfl⟩

/-- CHECKSIG has two operands. -/
theorem checkFound (linked : Linked p m) (hold : EvalHold E r)
    (read : Span p.readable E.vec 24) (even : E.vec.toNat % 8 = 0)
    (ratio : readLE m thirdAt 8 = third) (ratioRead : DataAccess p.readable thirdAt 8)
    (first : readLE m E.vec 8 = out) (last : readLE m (E.vec + 8#64) 8 = head + 48#64)
    (at_ : head = out + word (24 * count)) (small : count ≤ 8000000) :
    CheckedArrives p ⟨evalEntry + 2240, r, m⟩ fun t => t.pc = evalEntry + 7310 ∧ t.mem = m ∧
      EvalHold E t.regs ∧ t.regs 20 = third ∧ t.regs 6 = out ∧
      t.regs 15 = word (24 * (count + 2)) := by
  obtain ⟨r2, r3, r4, r9, -⟩ := hold.all
  obtain ⟨total, back, size, many, carry, -⟩ := two_operands at_ small
  have v8 := field_access read even 8#64 8 (by decide) (by decide)
  have v0 := first_access read even 8 (by decide) (by decide)
  have at1 : Piece.hash.base + 2797082#64 = thirdAt := by decide
  refine enterPiece .hash 610 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rw [total] at last
  rv_steps 3 code ex linked [r9, first, last, at1, ratio, size, many, carry,
    X86.Counts.distance, X86.Counts.span]
  exact ⟨_, .refl, by dsimp only; decide, rfl, hold.keep (by simp [evalKept, put_apply]), rfl, rfl,
    rfl⟩

end BtcLean.Impl.ISA.RV64.CoreEval
