import BtcLean.Impl.ISA.RV64.CoreLockTimeCode

/-!
  # Core's CheckSequence on RV64

  Checked claims:
  * `sequenceBody`: the function returns the answer of the reference and
    changes only its own stack.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Spend (sequenceAnswer)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)
open X86 (StackReads.eight)

set_option maxRecDepth 65536

variable {p : Permissions} {m base : Memory} {sp obj num tx rows back cell guard x y : Word}
  {r g : Nat → Word} {i : Nat} {version lock sequence : BitVec 32} {v : Int} {bit : Bool}

/-- The table entry of the stack guard, relative to the function. -/
private theorem sequenceGuard : coreRV64CheckSequenceBase + 7036658#64 = guardSlot := by decide

/-- The epilogue keeps the answer. -/
private theorem sequenceLeave (code : TimelockCode p m) (room : Room p 65776 1744 0 sp)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 65776) 67520 cell guard)
    (top : r 2 = sp + 18446744073709551584#64) (even : back.toNat % 2 = 0)
    (link : readLE m (sp + 18446744073709551608#64) 8 = back)
    (kept_ : readLE m (sp + 18446744073709551592#64) 8 = guard) (r14 : r 14 = cell)
    (keep : Changes (spots sp timelockSlots) base m) (top' : g 2 = sp)
    (kept : ∀ j ∈ saved, r j = g j) (answer : r 10 = if bit then 1#64 else 0#64) :
    CheckedArrives p ⟨coreRV64CheckSequenceBase + 96, r, m⟩ (TimelockDone sp back g base bit) := by
  have linked := (code .sequence).1
  have ex := (code .sequence).2
  simp only [Timelock.base, Timelock.image] at linked ex
  have g2 := seen.read
  have value := seen.value
  rv_steps 2 linked ex room [top, r14, link, kept_, value, BitVec.xor_self, bne,
    beq_self_eq_true]
  refine ⟨_, .refl, even_link even, ?_, keep, answer⟩
  simp only [saved, List.forall_mem_cons] at kept
  simp [saved, put_apply, *]

/-- The version is compared as an unsigned number. -/
private theorem old_version (x : BitVec 32) :
    decide ((BitVec.signExtend 64 x : Word).toNat ≤ 1) = decide (x.toNat < 2) := by
  have : (BitVec.signExtend 64 x : Word) ≤ 1#64 ↔ x < 2#32 := by bv_decide
  rw [BitVec.le_def, BitVec.lt_def] at this
  exact decide_eq_decide.mpr this

/-- The branch on the disable bit. -/
private theorem disabled (x : BitVec 32) :
    decide ((BitVec.signExtend 64 x : Word).toInt < (0#64 : Word).toInt) = x.msb := by
  rw [BitVec.msb_eq_toInt, BitVec.toInt_signExtend_of_le (by decide)]
  rfl

/-- The low bits of the input's sequence. -/
private theorem masked_sequence (s : BitVec 32) :
    (BitVec.signExtend 64 s &&& 4259839#64 : Word).toNat = s.toNat &&& 4259839 := by
  have : (BitVec.signExtend 64 s &&& 4259839#64 : Word) =
      (s &&& 4259839#32).zeroExtend 64 := by bv_decide
  rw [this]
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and]
  exact Nat.mod_eq_of_lt (by have := (s &&& 4259839#32).isLt; rw [BitVec.toNat_and] at this; omega)

/-- The low bits of the operand. -/
private theorem masked_number (pos : 0 ≤ v) (less : v < 2 ^ 63) :
    (4259839#64 &&& BitVec.ofInt 64 v).toNat = v.toNat &&& 4259839 := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le pos
  rw [BitVec.and_comm, BitVec.toNat_and, BitVec.ofInt_natCast, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  rfl

/-- A small number as a signed word. -/
private theorem small_signed (h : x.toNat < 2 ^ 31) : x.toInt = x.toNat := by
  rw [BitVec.toInt_eq_toNat_cond, ite_eq_left (by omega)]

/-- The code clears the upper half. -/
private theorem small_low (h : x.toNat < 2 ^ 31) : x <<< 32 >>> 32 = x := by
  have : x < 2147483648#64 := by
    rw [BitVec.lt_def]
    exact h
  bv_decide

/-- The answer of the last comparison. -/
private theorem order_test (hx : x.toNat < 2 ^ 31) (hy : y.toNat < 2 ^ 31) :
    ((if x.toInt < y.toInt then 1#64 else 0#64) ^^^ 1#64) &&& (255#64 : Word) =
      if decide (y.toNat ≤ x.toNat) = true then 1#64 else 0#64 := by
  rw [small_signed hx, small_signed hy]
  by_cases h : x.toNat < y.toNat
  · rw [ite_eq_left (by omega), ite_eq_right (by simp; omega)]
    decide
  · rw [ite_eq_right (by omega), ite_eq_left (by simp; omega)]
    decide

/-- The two comparisons after the test of the input's type flag `flag`. -/
private theorem sequenceCompare {Q : State → Prop} (flag : Bool) (code : TimelockCode p m)
    (hx : x.toNat < 2 ^ 31) (hy : y.toNat < 2 ^ 31) (r15 : r 15 = x) (r13 : r 13 = y)
    (r11 : r 11 = 4194304#64) (r10 : r 10 = 0)
    (done : ∀ {g : Nat → Word}, (∀ j ∈ 2 :: 14 :: saved, g j = r j) →
      g 10 = (if ((decide (y.toNat ≤ 4194303) == !flag) && decide (y.toNat ≤ x.toNat)) = true
        then 1#64 else 0#64) →
      CheckedArrives p ⟨coreRV64CheckSequenceBase + 96, g, m⟩ Q) :
    CheckedArrives p ⟨coreRV64CheckSequenceBase + (if flag then 76 else 112), r, m⟩ Q := by
  have linked := (code .sequence).1
  have ex := (code .sequence).2
  simp only [Timelock.base, Timelock.image] at linked ex
  have ys := small_signed hy
  have least : decide ((4194304#64 : Word).toInt ≤ y.toInt) = !decide (y.toNat ≤ 4194303) := by
    rw [ys, show (4194304#64 : Word).toInt = 4194304 by decide, ← decide_not, decide_eq_decide]
    omega
  have below : decide (y.toInt < (4194304#64 : Word).toInt) = decide (y.toNat ≤ 4194303) := by
    rw [ys, show (4194304#64 : Word).toInt = 4194304 by decide, decide_eq_decide]
    omega
  cases flag
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at done ⊢
    rv_steps 1 linked ex linked [r15, r13, r11, r10, least]
    by_cases b : y.toNat ≤ 4194303
    · simp only [b, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at done ⊢
      rv_steps 1 linked ex linked [r15, r13, r11, r10, small_low hx] 96
      exact done (by simp [saved, put_apply]) (order_test hx hy)
    · simp only [b, decide_false, Bool.not_false, ↓reduceIte] at done ⊢
      exact done (fun _ _ => rfl) (by simp [r10])
  · simp only [↓reduceIte, Bool.not_true] at done ⊢
    rv_steps 1 linked ex linked [r15, r13, r11, r10, below]
    by_cases b : y.toNat ≤ 4194303
    · simp only [b, decide_true, ↓reduceIte] at done ⊢
      exact done (fun _ _ => rfl) (by simp [r10])
    · simp only [b, decide_false, Bool.false_eq_true, ↓reduceIte] at done ⊢
      rv_steps 1 linked ex linked [r15, r13, r11, r10, small_low hx] 96
      exact done (by simp [saved, put_apply]) (order_test hx hy)

/-- The version is at least two and the sequence has no disable bit. The code
compares the low bits. -/
private theorem sequenceRest {Q : State → Prop} (code : TimelockCode p m)
    (reads : TimelockReads p m obj tx rows num i version lock sequence v)
    (two : 2 ≤ version.toNat) (active : sequence.msb = false)
    (r11 : r 11 = num) (r15 : r 15 = BitVec.signExtend 64 sequence) (r10 : r 10 = 0)
    (done : ∀ {g : Nat → Word} (bit : Bool), sequenceAnswer version sequence v = bit →
      (∀ j ∈ 2 :: 14 :: saved, g j = r j) → g 10 = (if bit then 1#64 else 0#64) →
      CheckedArrives p ⟨coreRV64CheckSequenceBase + 96, g, m⟩ Q) :
    CheckedArrives p ⟨coreRV64CheckSequenceBase + 56, r, m⟩ Q := by
  have linked := (code .sequence).1
  have ex := (code .sequence).2
  simp only [Timelock.base, Timelock.image] at linked ex
  have nr := reads.numRead
  have lowX := masked_sequence sequence
  have lowY := masked_number reads.pos reads.less
  have small (n : Nat) : n &&& 4259839 < 2 ^ 31 :=
    Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have answer : sequenceAnswer version sequence v =
      ((decide (v.toNat &&& 4259839 ≤ 4194303) ==
        !!decide (sequence.toNat &&& 4259839 ≤ 4194303)) &&
        decide (v.toNat &&& 4259839 ≤ sequence.toNat &&& 4259839)) := by
    rw [sequenceAnswer, active, decide_eq_true two, Bool.not_not, Bool.beq_comm]
    rfl
  rv_steps 1 linked ex linked [r11, r15, reads.number, lowX]
  by_cases a : sequence.toNat &&& 4259839 ≤ 4194303
  · simp only [a, decide_true, Bool.not_true] at answer
    rw [ite_eq_left (decide_eq_true (by omega))]
    exact sequenceCompare (x := BitVec.signExtend 64 sequence &&& 4259839#64)
      (y := 4259839#64 &&& BitVec.ofInt 64 v) false code (lowX ▸ small sequence.toNat)
      (lowY ▸ small v.toNat) rfl rfl rfl r10 fun kept low => done _ answer (fun j mem =>
        (kept j mem).trans ((by simp [saved, put_apply] : ∀ j ∈ 2 :: 14 :: saved, _ = _) j mem))
        (by simpa only [lowX, lowY] using low)
  · simp only [a, decide_false, Bool.not_false] at answer
    rw [ite_eq_right (by rw [decide_eq_true_iff]; omega)]
    exact sequenceCompare (x := BitVec.signExtend 64 sequence &&& 4259839#64)
      (y := 4259839#64 &&& BitVec.ofInt 64 v) true code (lowX ▸ small sequence.toNat)
      (lowY ▸ small v.toNat) rfl rfl rfl r10 fun kept low => done _ answer (fun j mem =>
        (kept j mem).trans ((by simp [saved, put_apply] : ∀ j ∈ 2 :: 14 :: saved, _ = _) j mem))
        (by simpa only [lowX, lowY] using low)

/-- The function returns the answer of the reference. -/
theorem sequenceBody (code : TimelockCode p m) (room : Room p 65776 1744 0 sp)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 65776) 67520 cell guard)
    (top : r 2 = sp) (link : r 1 = back) (even : back.toNat % 2 = 0)
    (checker : r 10 = obj) (from_ : r 11 = num)
    (reads : TimelockReads p m obj tx rows num i version lock sequence v)
    (one : Clear (spots sp timelockSlots) obj 40) (two : Clear (spots sp timelockSlots) tx 56)
    (three : Clear (spots sp timelockSlots) (rows + word (104 * i) + 72#64) 4)
    (four : Clear (spots sp timelockSlots) num 8) :
    CheckedArrives p ⟨coreRV64CheckSequenceBase, r, m⟩
      (TimelockDone sp back r m (sequenceAnswer version sequence v)) := by
  have linked := (code .sequence).1
  have ex := (code .sequence).2
  simp only [Timelock.base, Timelock.image] at linked ex
  rw [show coreRV64CheckSequenceBase = coreRV64CheckSequenceBase + 0 by decide]
  have o8 := field_access reads.objRead reads.objEven 8#64 8 (by decide) (by decide)
  have g1 := seen.slotRead
  have g2 := seen.read
  have t48 := field_access reads.txRead reads.txEven 48#64 4 (by decide) (by decide)
  have nr := reads.numRead
  rv_steps 2 linked ex room [top, link, checker, from_, reads.txAt, sequenceGuard, seen.slot,
    seen.value, reads.versionAt]
  have keep : Changes (spots sp timelockSlots) m (storeLE 8 (storeLE 8 m
      (sp + 18446744073709551592#64) guard) (sp + 18446744073709551608#64) back) :=
    (Changes.store (off := 8) (List.mem_singleton_self _) (by decide)
      (by rw [BitVec.add_assoc]; exact congrArg (sp + ·) (by decide)) _ _).trans
      (.store (off := 24) (List.mem_singleton_self _) (by decide)
        (by rw [BitVec.add_assoc]; exact congrArg (sp + ·) (by decide)) _ _)
  have linkAt := StackReads.eight (storeLE 8 m (sp + 18446744073709551592#64) guard)
    (sp + 18446744073709551608#64) back
  have guardAt : readLE (storeLE 8 (storeLE 8 m (sp + 18446744073709551592#64) guard)
      (sp + 18446744073709551608#64) back) (sp + 18446744073709551592#64) 8 = guard :=
    (X86.StackReads.skip _ _ (by decide)).trans (StackReads.eight _ _ _)
  have reads' := reads.changes keep one two three four
  have code' := code.changes keep (room.spots (by decide))
  have seen' := seen.step keep timelockPart .refl
  generalize storeLE 8 (storeLE 8 m (sp + 18446744073709551592#64) guard)
    (sp + 18446744073709551608#64) back = heap at *
  have done {g : Nat → Word} (bit : Bool) (same : sequenceAnswer version sequence v = bit)
      (top_ : g 2 = sp + 18446744073709551584#64) (g14 : g 14 = cell)
      (kept : ∀ j ∈ saved, g j = r j) (answer : g 10 = if bit then 1#64 else 0#64) :
      CheckedArrives p ⟨coreRV64CheckSequenceBase + 96, g, heap⟩
        (TimelockDone sp back r m (sequenceAnswer version sequence v)) :=
    same ▸ sequenceLeave code' room seen' top_ even linkAt guardAt g14 keep top kept answer
  have o20 := field_access reads.objRead reads.objEven 20#64 4 (by decide) (by decide)
  have t0 := first_access reads.txRead reads.txEven 8 (by decide) (by decide)
  have rr := reads.rowRead
  rv_steps 1 linked ex room [checker, old_version]
  by_cases a : version.toNat < 2
  · simp only [a, decide_true, ↓reduceIte]
    exact done false (by simp [sequenceAnswer, a]) rfl rfl (by simp [saved, put_apply]) rfl
  simp only [a, decide_false, Bool.false_eq_true, ↓reduceIte]
  rv_steps 1 linked ex room [checker, reads'.index, reads'.rowsAt, timelock_row]
  have value : readLE heap (rows + (word (104 * i) + 72#64)) 4 =
      readLE heap (rows + word (104 * i) + 72#64) 4 := by rw [BitVec.add_assoc]
  rw [value, reads'.sequenceAt, disabled]
  refine ⟨by simpa only [BitVec.add_assoc] using rr, ?_⟩
  by_cases b : sequence.msb = true
  · simp only [b, ↓reduceIte]
    exact done false (by simp [sequenceAnswer, b]) rfl rfl (by simp [saved, put_apply]) rfl
  simp only [b, Bool.false_eq_true, ↓reduceIte]
  exact sequenceRest code' reads' (by omega) (by simpa using b) from_ rfl rfl
    fun bit same keep answer => done bit same (keep 2 (by simp)) (keep 14 (by simp))
      (fun j mem => (keep j (by simp [mem])).trans
        ((by simp [saved, put_apply] : ∀ j ∈ saved, _ = _) j mem)) answer

end BtcLean.Impl.ISA.RV64.CoreEval
