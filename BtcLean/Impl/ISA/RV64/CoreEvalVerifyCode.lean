import BtcLean.Impl.ISA.RV64.CoreEvalControlCode
import BtcLean.Impl.ISA.RV64.CoreEvalDropCode
import BtcLean.Impl.ISA.RV64.CoreEvalTruth

/-!
  # The code of OP_VERIFY on RV64

  The handler looks for the first byte of the top element that is not zero.
  A true element is removed. A false one stays, and the script fails.

  Checked claims:
  * `verifyTest`: the test agrees with the reference function `castToBool`.
  * An empty stack gives the status 17 and a false element the status 10.
  * The machine steps of the removal, up to the size check of the loop.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (castToBool castToBool_zero_cons)
open CoreSpend

set_option maxRecDepth 65536

private def mainRaw := isa_region coreRV64EvalScript 4282 134
private def falseRaw := isa_region coreRV64EvalScript 13738 20
private def emptyRaw := isa_region coreRV64EvalScript 14766 20
private def restRaw := isa_region coreRV64EvalScript 2686 22

private def mainCode := mainRaw.val
private def falseCode := falseRaw.val
private def emptyCode := emptyRaw.val
private def restCode := restRaw.val

private def mainSlice : Slice := ⟨4282, mainCode, by decide +kernel, _, by decide +kernel,
  mainRaw.property⟩
private def falseSlice : Slice := ⟨13738, falseCode, by decide +kernel, _, by decide +kernel,
  falseRaw.property⟩
private def emptySlice : Slice := ⟨14766, emptyCode, by decide +kernel, _, by decide +kernel,
  emptyRaw.property⟩
private def restSlice : Slice := ⟨2686, restCode, by decide +kernel, _, by decide +kernel,
  restRaw.property⟩

variable {p : Permissions} {m : Memory} {sp err altHi altLo vec out head data a : Word}
  {r : Nat → Word} {count c i left : Nat} {bytes : List UInt8}

/-- A false element stays on the stack and the script fails. -/
theorem verifyFalse (linked : Linked p m) (room : Room p 65776 1744 0 sp) :
    Fails p 13738 10 m sp := by
  intro err altHi altLo r top errAt first last some write
  have null : (err == 0#64) = false := by simpa using some
  refine enterSlice falseSlice falseCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 3 code ex room [top, first, last, errAt, null]
  exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply], rfl, rfl, rfl, rfl⟩

/-- OP_VERIFY fails on an empty stack. -/
theorem verifyNothing (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (vecAt : r 9 = vec) (read : Span p.readable vec 24)
    (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = out) (top : r 2 = sp) (errAt : r 19 = err)
    (alt : readLE m (sp + 336#64) 8 = altLo) (altEnd : readLE m (sp + 344#64) 8 = altHi)
    (some : err ≠ 0) (write : DataAccess p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 4282, r, m⟩ (FailedAt r altHi altLo (storeLE 4 m err 17)) := by
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  have null : (err == 0#64) = false := by simpa using some
  refine enterSlice mainSlice mainCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 2 code ex room [vecAt, first, last, bne, beq_self_eq_true]
  refine enterSlice emptySlice emptyCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 3 code ex room [top, alt, altEnd, errAt, null]
  exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply], rfl, rfl, rfl, rfl⟩

/-- The registers that the test uses. -/
private def testRegs : List Nat := [11, 12, 13, 14, 15, 16, 17]

/-- The search for the first byte that is not zero. -/
private theorem verifyLoop (linked : Linked p m) (at_ : r 12 = data)
    (size : r 11 = word bytes.length) (index : r 15 = word i) (same : r 14 = word i)
    (small : bytes.length ≤ 520) (can : Span p.readable data bytes.length)
    (from_ : ShaReply.argument m data (word bytes.length) = bytes)
    (more : i + left = bytes.length) (pos : 0 < left) :
    CheckedArrives p ⟨evalEntry + 4350, r, m⟩ (fun t =>
      t.pc = (if castToBool (bytes.drop i) then evalEntry + 4378 else evalEntry + 13738) ∧
      (∀ j ∉ [11, 13, 14, 15], t.regs j = r j) ∧ t.mem = m) := by
  induction left generalizing i r with
  | zero => omega
  | succ left hyp =>
    have lt : i < bytes.length := by omega
    have byte := slice_byte from_ lt
    have load : DataAccess p.readable (data + word i) 1 :=
      ⟨Nat.mod_one _, can.field i 1 (by omega)⟩
    refine enterSlice mainSlice mainCode 68 linked rfl (by decide) fun code ex => ?_
    rw [List.drop_eq_getElem_cons lt]
    by_cases zero : bytes[i] = 0
    · have test := byteZero.trans (decide_eq_true zero)
      rw [zero, castToBool_zero_cons]
      rv_steps 1 code ex linked [at_, size, index, same, Btcd.RiscV.readByte, byte, test]
      by_cases last : i + 1 < bytes.length
      · rv_steps 1 code ex linked [at_, size, index, same, nextIndex (i := i) (by omega),
          X86.Counts.value (show i + 1 < 2 ^ 64 by omega),
          X86.Counts.value (show bytes.length < 2 ^ 64 by omega), last]
        rw [show mainSlice.base + 68#64 = evalEntry + 4350 by decide]
        generalize regs : put _ _ _ = q
        have old (j : Nat) (other : j ∉ [11, 13, 14, 15]) : q j = r j := by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at other
          simp [← regs, put_apply, other]
        have reg (j : Nat) (v : Word) (at_ : put _ _ _ j = v) : q j = v := regs ▸ at_
        obtain ⟨t, path, pc, kept, same⟩ := hyp (i := i + 1) (r := q)
          ((old 12 (by decide)).trans at_) (reg 11 _ size)
          (reg 15 _ (addSigned (k := 1) (by omega)))
          (reg 14 _ rfl) (by omega) (by omega)
        exact ⟨t, path, pc, fun j other => (kept j other).trans (old j other), same⟩
      · rv_steps 2 code ex linked [at_, size, index, same, nextIndex (i := i) (by omega),
          X86.Counts.value (show i + 1 < 2 ^ 64 by omega),
          X86.Counts.value (show bytes.length < 2 ^ 64 by omega), last]
        rw [List.drop_eq_nil_of_le (by omega)]
        exact ⟨_, .refl, by dsimp only; decide, fun j other => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at other
          simp [put_apply, other], rfl⟩
    · have test := byteZero.trans (decide_eq_false zero)
      have rest : decide (bytes.length = i + 1) = decide (bytes.drop (i + 1) = []) := by
        rw [decide_eq_decide, List.drop_eq_nil_iff]
        omega
      rw [X86.castToBool_some zero, ← rest]
      have ends := X86.lastByte lt small
      by_cases last : bytes.length = i + 1
      · rw [decide_eq_true last] at ends ⊢
        by_cases sign : bytes[i] = 0x80
        · have signed := byteSign.trans (decide_eq_true sign)
          rv_steps 4 code ex linked [at_, size, index, same, Btcd.RiscV.readByte, byte, test, ends,
            signed, bne]
          rw [decide_eq_true sign]
          exact ⟨_, .refl, by dsimp only; decide, fun j other => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at other
            simp [put_apply, other], rfl⟩
        · have signed := byteSign.trans (decide_eq_false sign)
          rv_steps 3 code ex linked [at_, size, index, same, Btcd.RiscV.readByte, byte, test, ends,
            signed, bne]
          rw [decide_eq_false sign]
          exact ⟨_, .refl, by dsimp only; decide, fun j other => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at other
            simp [put_apply, other], rfl⟩
      · rw [decide_eq_false last] at ends ⊢
        rv_steps 2 code ex linked [at_, size, index, same, Btcd.RiscV.readByte, byte, test, ends,
          bne]
        exact ⟨_, .refl, by rw [Bool.false_and]; dsimp only; decide, fun j other => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at other
          simp [put_apply, other], rfl⟩

/-- The top element is tested. -/
theorem verifyTest (linked : Linked p m)
    (vecAt : r 9 = vec) (read : Span p.readable vec 24)
    (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = head + 24#64)
    (at_ : head = out + word (24 * count)) (few : count ≤ 8000511)
    (source : Span p.readable head 24) (headEven : head.toNat % 8 = 0)
    (begin_ : readLE m head 8 = data)
    (end_ : readLE m (head + 8#64) 8 = data + word bytes.length) (small : bytes.length ≤ 520)
    (can : Span p.readable data bytes.length)
    (from_ : ShaReply.argument m data (word bytes.length) = bytes) :
    CheckedArrives p ⟨evalEntry + 4282, r, m⟩ (fun t =>
      t.pc = (if castToBool bytes then evalEntry + 4378 else evalEntry + 13738) ∧
      (∀ j ∈ evalKept, t.regs j = r j) ∧ t.regs 16 = out ∧ t.regs 17 = head + 24#64 ∧
      t.mem = m) := by
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  have s8 := field_access source headEven 8#64 8 (by decide) (by decide)
  have s0 := first_access source headEven 8 (by decide) (by decide)
  obtain ⟨some, other, -⟩ := end_differs at_ few
  have back : head + (24#64 + (-out + (18446744073709551592#64 + out))) = head := by bv_omega
  have back8 : head + (24#64 + (-out + (18446744073709551592#64 + (out + 8#64)))) =
      head + 8#64 := by bv_omega
  refine enterSlice mainSlice mainCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 2 code ex linked [vecAt, first, last, some, other, bne]
  by_cases none : bytes = []
  · subst none
    have zero : (data + word ([] : List UInt8).length == data) = true := by simp [word]
    rv_steps 2 code ex linked [back, back8, begin_, end_, zero, bne]
    exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], rfl, rfl, rfl⟩
  · have pos := List.length_pos_of_ne_nil none
    have full := X86.Counts.differ data (n := bytes.length) pos (by omega)
    rv_steps 2 code ex linked [back, back8, begin_, end_, full, bne, X86.Counts.distance]
    rw [show mainSlice.base + 68#64 = evalEntry + 4350 by decide]
    generalize regs : put _ _ _ = q
    have old (j : Nat) (other : j ∉ testRegs) : q j = r j := by
      simp only [testRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at other
      simp [← regs, put_apply, other]
    have reg (j : Nat) (v : Word) (at_ : put _ _ _ j = v) : q j = v := regs ▸ at_
    obtain ⟨t, path, pc, kept, same⟩ := verifyLoop (i := 0) (left := bytes.length)
      (r := q) linked (reg 12 _ rfl) (reg 11 _ rfl) (reg 15 _ rfl) (reg 14 _ rfl) small can from_
      (by omega) pos
    refine ⟨t, path, pc, fun j mem => (kept j ?_).trans (old j ?_), (kept 16 (by decide)).trans
      (reg 16 _ rfl), (kept 17 (by decide)).trans (reg 17 _ rfl), same⟩ <;>
    · revert j
      decide

/-- The end of the stack moves back by one header. -/
theorem verifyDrop (linked : Linked p m)
    (vecAt : r 9 = vec) (writeVec : Span p.writable vec 24) (even : vec.toNat % 8 = 0)
    (ended : r 17 = head + 24#64) (start : r 16 = out)
    (source : Span p.readable head 24) (headEven : head.toNat % 8 = 0)
    (apart : Apart (vec, 24) (head, 24))
    (begin_ : readLE m head 8 = a) (stop_ : readLE m (head + 16#64) 8 = a + word c) :
    CheckedArrives p ⟨evalEntry + 4378, r, m⟩ (Shortened r m vec head a c (evalEntry + 4404)
      fun t => t.pc = evalEntry + 4410 ∧ t.regs 15 = head ∧ t.regs 16 = out) := by
  have w8 := field_access writeVec even 8#64 8 (by decide) (by decide)
  have s16 := field_access source headEven 16#64 8 (by decide) (by decide)
  have s0 := first_access source headEven 8 (by decide) (by decide)
  have gap (h : Memory) (v : Word) :
      readLE (storeLE 8 h (vec + 8#64) v) (head + 16#64) 8 = readLE h (head + 16#64) 8 :=
    apart.fields (k := 8) (n := 8) 8#64 16#64 (by decide) (by decide)
  refine enterSlice mainSlice mainCode 96 linked rfl (by decide) fun code ex => ?_
  by_cases none : a = 0#64
  · rv_steps 2 code ex linked [vecAt, ended, begin_, none, beq_self_eq_true] 128
    refine ⟨_, .refl, rfl, by simp [evalKept, put_apply], ?_⟩
    rw [ite_eq_left (show (0#64 : Word) = 0 from rfl)]
    exact ⟨by dsimp only; decide, rfl, start⟩
  · have full : (a == 0#64) = false := by simpa using none
    rv_steps 3 code ex linked [vecAt, ended, begin_, full, gap, stop_, X86.Counts.distance]
    refine ⟨_, .refl, rfl, by simp [evalKept, put_apply], ?_⟩
    rw [ite_eq_right (show ¬a = 0 from none)]
    exact ⟨by dsimp only [HeapService.base]; decide, rfl, rfl, rfl⟩

/-- The elements that are left are counted. -/
theorem verifyCounted (linked : Linked p m) (room : Room p 65776 1744 0 sp) (top : r 2 = sp)
    (from_ : r 16 = out) (ended : r 15 = out + word (24 * count)) (small : count ≤ 8000512)
    (alt : readLE m (sp + 336#64) 8 = altLo) (altEnd : readLE m (sp + 344#64) 8 = altHi)
    (ratio : readLE m thirdAt 8 = third) (ratioRead : DataAccess p.readable thirdAt 8) :
    CheckedArrives p ⟨evalEntry + 4410, r, m⟩ (Counted r altHi altLo count m) := by
  have at_ : restSlice.base + 2796026#64 = thirdAt := by decide
  refine enterSlice mainSlice mainCode 128 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [from_, ended]
  refine enterSlice restSlice restCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [top, alt, altEnd, at_, ratio,
    elements out (show count ≤ 10000000 by omega)]
  exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], rfl, rfl, rfl, rfl, rfl⟩

/-- After a release both ends of the stack are read again. -/
theorem verifyRemoved (linked : Linked p m) (room : Room p 65776 1744 0 sp) (top : r 2 = sp)
    (vecAt : r 9 = vec) (read : Span p.readable vec 24)
    (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = out + word (24 * count)) (small : count ≤ 8000512)
    (alt : readLE m (sp + 336#64) 8 = altLo) (altEnd : readLE m (sp + 344#64) 8 = altHi)
    (ratio : readLE m thirdAt 8 = third) (ratioRead : DataAccess p.readable thirdAt 8) :
    CheckedArrives p ⟨evalEntry + 4404, r, m⟩ (Counted r altHi altLo count m) := by
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  have at_ : restSlice.base + 2796026#64 = thirdAt := by decide
  refine enterSlice mainSlice mainCode 122 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [vecAt, first, last]
  refine enterSlice restSlice restCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [top, alt, altEnd, at_, ratio,
    elements out (show count ≤ 10000000 by omega)]
  exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreEval
