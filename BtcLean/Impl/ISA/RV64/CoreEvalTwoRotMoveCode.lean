import BtcLean.Impl.ISA.RV64.CoreEvalMoveSite
import BtcLean.Impl.ISA.RV64.CoreEvalSaveSite

/-!
  # The loop of OP_2ROT on RV64

  Checked claims:
  * `twoRotMove`: one step moves a header down by two places.
  * `twoRotNext` and `twoRotLeave`: the loop makes four steps, and then the end
    of the stack moves back by two places.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)

set_option maxRecDepth 65536

private def stepRaw := isa_region coreRV64EvalScript 9990 110

private def stepCode := stepRaw.val

private def stepSlice : Slice := ⟨9990, stepCode, by decide +kernel, _, by decide +kernel,
  stepRaw.property⟩

variable {p : Permissions} {m : Memory} {E : EvalCall} {out : Word} {u : State}
  {count cap i : Nat}

/-- The registers in the loop. X8 has the header that moves next, `i` places
above the first one. -/
def twoRotRegs (out : Word) (count i : Nat) : List (Nat × Word) :=
  [(8, out + word (24 * (count + i + 2))), (25, out + word (24 * (count + 2))),
    (26, out + word (24 * (count + 6))), (20, third)]

/-- The code moves one header down by two places. -/
theorem twoRotMove : MoveCode (24 * 2) 9990 10040 := by
  intro p m E dst a0 b0 b1 b2 c r linked room R W even at_ h0 h2 h3 h4 h5
  simp only [word, Nat.reduceMul, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
    at R W at_ h3 h4 h5 ⊢
  obtain ⟨⟨⟨R0, R1, R2⟩, -⟩, R3, R4, R5⟩ := threeFields R even
  obtain ⟨⟨⟨W0, W1, W2⟩, -⟩, W3, W4, W5⟩ := threeFields W even
  refine enterSlice stepSlice stepCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 6 code ex room [at_, h0, h2, h3, h4, h5]
  generalize heapEq : storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m
    dst b0) (dst + 8#64) b1) (dst + 16#64) b2) (dst + 48#64) 0#64) (dst + 56#64) 0#64)
    (dst + 64#64) 0#64 = heap at *
  have built : Changes ((dst, 24) :: (dst + 48#64, 24) :: spots E.sp []) m heap := by
    rw [← heapEq]
    repeat first
      | with_reducible exact Changes.refl
      | with_reducible refine objectStore ?_ _ (by decide)
      | with_reducible refine objectStoreFirst ?_ (by decide)
      | with_reducible refine secondStore ?_ _ (by decide)
  have fields : (readLE heap dst 8 = b0 ∧ readLE heap (dst + 8#64) 8 = b1 ∧
      readLE heap (dst + 16#64) 8 = b2) ∧ readLE heap (dst + 48#64) 8 = 0#64 ∧
      readLE heap (dst + 56#64) 8 = 0#64 ∧ readLE heap (dst + 64#64) 8 = 0#64 := by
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

/-- The loop goes on to the next header. -/
theorem twoRotNext (b : Body p u.mem E out (count + 6) cap) (more : i < 3)
    (site : Reach E 10040 (twoRotRegs out count i) u) :
    CheckedArrives p u fun t => t.mem = u.mem ∧ Reach E 9990 (twoRotRegs out count (i + 1)) t := by
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨⟨pcE, hold⟩, regs⟩ := site
  dsimp only at *
  subst pcE
  simp only [Regs, twoRotRegs, List.forall_mem_cons] at regs
  have fits := b.fits
  have small := b.small
  have next : out + (word (24 * (count + i + 2)) + 24#64) =
      out + word (24 * (count + (i + 1) + 2)) := by
    rw [show 24 * (count + (i + 1) + 2) = 24 * (count + i + 2) + 24 by omega, ← X86.Counts.add]
  have differ : (out + word (24 * (count + 6)) == out + word (24 * (count + (i + 1) + 2))) =
      false := by
    simp only [beq_eq_false_iff_ne, ne_eq, BitVec.add_right_inj]
    intro eq
    have := congrArg BitVec.toNat eq
    rw [X86.Counts.value (by omega), X86.Counts.value (by omega)] at this
    omega
  refine enterSlice stepSlice stepCode 50 b.linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex b.room [regs, next, differ, bne]
  exact ⟨_, .refl, rfl, ⟨by dsimp only; decide, hold.keep (by simp [evalKept, put_apply])⟩,
    by simp [Regs, twoRotRegs, put_apply, regs]⟩

/-- After the last header the end of the stack moves back by two places. -/
theorem twoRotLeave (b : Body p u.mem E out (count + 6) cap)
    (site : Reach E 10040 (twoRotRegs out count 3) u)
    (h0 : readLE u.mem (out + word (24 * (count + 4))) 8 = 0#64)
    (h1 : readLE u.mem (out + word (24 * (count + 5))) 8 = 0#64) :
    CheckedArrives p u fun t =>
      t.mem = storeLE 8 u.mem (E.vec + 8#64) (out + word (24 * (count + 4))) ∧
      Reach E 10094 (atEnd t.mem E.vec ++ [(20, third)]) t := by
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨⟨pcE, hold⟩, regs⟩ := site
  dsimp only at *
  subst pcE
  have r9 := hold.all.2.2.2.1
  have fits := b.fits
  have small := b.small
  have last := b.last
  have place (j : Nat) : out + word (24 * (count + j)) = out + word (24 * count) + word (24 * j) :=
    end_of rfl
  have R := b.read count 6 (by decide) fits
  have even := b.even count
  have R4 := field_access R even 96#64 8 (by decide) (by decide)
  have R5 := field_access R even 120#64 8 (by decide) (by decide)
  have v8 := field_access b.readVec b.evenVec 8#64 8 (by decide) (by decide)
  have w8 := field_access b.writeVec b.evenVec 8#64 8 (by decide) (by decide)
  simp only [Regs, twoRotRegs, List.forall_mem_cons] at regs
  simp only [show count + 3 + 2 = count + 5 by omega, place, word, Nat.reduceMul]
    at regs last h0 h1 ⊢
  generalize out + BitVec.ofNat 64 (24 * count) = head at *
  have back : head + (144#64 + -(head + 48#64)) = 96#64 := by
    rw [← BitVec.add_assoc, ← BitVec.sub_eq_add_neg]
    bv_omega
  have ne4 : (head + 144#64 == head + 96#64) = false := by simp
  have ne5 : (head + 144#64 == head + 120#64) = false := by simp
  refine enterSlice stepSlice stepCode 50 b.linked rfl (by decide) fun code ex => ?_
  rv_steps 7 code ex b.room [r9, regs, last, back, h0, h1, ne4, ne5, bne, beq_self_eq_true] 104
  refine ⟨_, .refl, rfl, ⟨by dsimp only; decide, hold.keep (by simp [evalKept, put_apply])⟩, ?_⟩
  simp [Regs, atEnd, put_apply, regs, X86.StackReads.eight]

end BtcLean.Impl.ISA.RV64.CoreEval
