import BtcLean.Impl.ISA.RV64.CoreEvalDropCode
import BtcLean.Impl.ISA.RV64.CoreEvalNumberPush

/-!
  # The end of the binary arithmetic opcodes on RV64

  After the push the handler counts the elements. NUMEQUALVERIFY then tests
  the number that it has just pushed.

  Checked claims:
  * The other opcodes go back to the loop with the count.
  * NUMEQUALVERIFY removes the number one again and gives the status 14 for
    the number zero.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

set_option maxRecDepth 65536

private def verdictRaw := isa_region coreRV64EvalScript 6906 118
private def leaveRaw := isa_region coreRV64EvalScript 2700 8
private def removeRaw := isa_region coreRV64EvalScript 6436 10
private def recountRaw := isa_region coreRV64EvalScript 3884 20

private def verdictCode := verdictRaw.val
private def leaveCode := leaveRaw.val
private def removeCode := removeRaw.val
private def recountCode := recountRaw.val

private def verdictSlice : Slice := ⟨6906, verdictCode, by decide +kernel, _, by decide +kernel,
  verdictRaw.property⟩
private def leaveSlice : Slice := ⟨2700, leaveCode, by decide +kernel, _, by decide +kernel,
  leaveRaw.property⟩
private def removeSlice : Slice := ⟨6436, removeCode, by decide +kernel, _, by decide +kernel,
  removeRaw.property⟩
private def recountSlice : Slice := ⟨3884, recountCode, by decide +kernel, _,
  by decide +kernel, recountRaw.property⟩

variable {p : Permissions} {m : Memory} {sp err altHi altLo vec out head a : Word}
  {r : Nat → Word} {count op : Nat}

/-- The test for the opcode NUMEQUALVERIFY. -/
private theorem op_test : ∀ op < 256,
    (BitVec.signExtend 64 (BitVec.truncate 32 (word op)) == 157#64) = decide (op = 0x9d) := by
  decide +kernel

/-- The opcode passes this test. -/
private theorem own_test :
    ((BitVec.signExtend 64 (BitVec.truncate 32 (157#64 : Word)) : Word) == 157#64) = true := by
  decide

/-- The other opcodes go back to the loop. -/
theorem binaryCount (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (top : r 2 = sp) (vecAt : r 9 = vec) (read : Span p.readable vec 24)
    (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = out + word (24 * count)) (small : count ≤ 8000512)
    (ratio : r 20 = third) (code : readLE m (sp + 204#64) 4 = word op) (byte : op < 256)
    (other : op ≠ 0x9d) (alt : readLE m (sp + 336#64) 8 = altLo)
    (altEnd : readLE m (sp + 344#64) 8 = altHi) :
    CheckedArrives p ⟨evalEntry + 6906, r, m⟩ (Counted r altHi altLo count m) := by
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  have test := op_test op byte
  rw [decide_eq_false other] at test
  have whole := linked
  refine enterSlice verdictSlice verdictCode 0 linked rfl (by decide) fun code' ex => ?_
  rv_steps 2 code' ex room [top, vecAt, first, last, ratio, code, test,
    elements out (show count ≤ 10000000 by omega)]
  refine enterSlice leaveSlice leaveCode 0 whole rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [top, alt, altEnd]
  exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], rfl, rfl, ratio, rfl, rfl⟩

/-- The number one passes the test, and its element is removed. -/
theorem verifyOne (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (top : r 2 = sp) (vecAt : r 9 = vec) (read : Span p.readable vec 24)
    (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = head + 24#64)
    (at_ : head = out + word (24 * count)) (small : count ≤ 8000511)
    (source : Span p.readable head 24) (headEven : head.toNat % 8 = 0)
    (code : readLE m (sp + 204#64) 4 = 157#64)
    (begin_ : readLE m head 8 = a) (end_ : readLE m (head + 8#64) 8 = a + word 1)
    (can : DataAccess p.readable a 1) (byte : readLE m a 1 = 1) :
    CheckedArrives p ⟨evalEntry + 6906, r, m⟩ (fun t =>
      t.pc = coreRV64PopStackBase ∧ t.regs 1 = evalEntry + 6442 ∧ t.regs 10 = vec ∧
      (∀ j ∈ 20 :: evalKept, t.regs j = r j) ∧ t.mem = m) := by
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  have s8 := field_access source headEven 8#64 8 (by decide) (by decide)
  have s0 := first_access source headEven 8 (by decide) (by decide)
  obtain ⟨some, other, -⟩ := end_differs at_ small
  have back : out + (head + (24#64 + (-out + 18446744073709551592#64))) = head := by bv_omega
  have back8 : out + (head + (24#64 + (-out + 18446744073709551600#64))) = head + 8#64 := by
    bv_omega
  have more : (a + word 1 == a) = false := by simp
  have whole := linked
  refine enterSlice verdictSlice verdictCode 0 linked rfl (by decide) fun code' ex => ?_
  rv_steps 7 code' ex room [top, vecAt, first, last, code, own_test, other, bne, back, back8,
    begin_, end_, more, byte, X86.Counts.distance, BitVec.add_zero,
    show word 1 + 18446744073709551615#64 = 0#64 by decide,
    show ((1#64 : Word) == 0#64) = false by decide, beq_self_eq_true,
    show ((1#64 : Word) == 128#64) = false by decide]
  refine enterSlice removeSlice removeCode 0 whole rfl (by decide) fun code' ex => ?_
  rv_steps 1 code' ex room [vecAt]
  exact ⟨_, .refl, by dsimp only; decide, (by decide : removeSlice.base + 6#64 = _), rfl,
    by simp [evalKept, put_apply], rfl⟩

/-- The number zero does not. -/
theorem verifyZero (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (top : r 2 = sp) (vecAt : r 9 = vec) (read : Span p.readable vec 24)
    (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = head + 24#64)
    (at_ : head = out + word (24 * count)) (small : count ≤ 8000511)
    (source : Span p.readable head 24) (headEven : head.toNat % 8 = 0)
    (code : readLE m (sp + 204#64) 4 = 157#64)
    (begin_ : readLE m head 8 = a) (end_ : readLE m (head + 8#64) 8 = a)
    (errAt : r 19 = err) (alt : readLE m (sp + 336#64) 8 = altLo)
    (altEnd : readLE m (sp + 344#64) 8 = altHi) (some : err ≠ 0)
    (write : DataAccess p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 6906, r, m⟩ (FailedAt r altHi altLo (storeLE 4 m err 14)) := by
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  have s8 := field_access source headEven 8#64 8 (by decide) (by decide)
  have s0 := first_access source headEven 8 (by decide) (by decide)
  obtain ⟨-, other, -⟩ := end_differs at_ small
  have back : out + (head + (24#64 + (-out + 18446744073709551592#64))) = head := by bv_omega
  have back8 : out + (head + (24#64 + (-out + 18446744073709551600#64))) = head + 8#64 := by
    bv_omega
  have null : (err == 0#64) = false := by simpa using some
  refine enterSlice verdictSlice verdictCode 0 linked rfl (by decide) fun code' ex => ?_
  rv_steps 6 code' ex room [top, vecAt, first, last, code, own_test, other, bne, back, back8,
    begin_, end_, beq_self_eq_true, errAt, alt, altEnd, null]
  exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply], rfl, rfl, rfl, rfl⟩

/-- After popstack the elements are counted. -/
theorem verifyBack (linked : Linked p m) (room : Room p 65776 1744 0 sp) (top : r 2 = sp)
    (vecAt : r 9 = vec) (read : Span p.readable vec 24)
    (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = out + word (24 * count)) (small : count ≤ 8000512)
    (alt : readLE m (sp + 336#64) 8 = altLo) (altEnd : readLE m (sp + 344#64) 8 = altHi)
    (ratio : r 20 = third) :
    CheckedArrives p ⟨evalEntry + 6442, r, m⟩ (Counted r altHi altLo count m) := by
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  have whole := linked
  refine enterSlice removeSlice removeCode 6 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room []
  refine enterSlice recountSlice recountCode 0 whole rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [top, vecAt, first, last, alt, altEnd, ratio,
    elements out (show count ≤ 10000000 by omega)]
  exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], rfl, rfl, ratio, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreEval
