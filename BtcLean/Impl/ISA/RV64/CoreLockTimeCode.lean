import BtcLean.Impl.ISA.RV64.CoreEvalHelperCall
import BtcLean.Impl.ISA.RV64.CoreTimelockReads
import BtcLean.Impl.ISA.Spend.TimelockRule

/-!
  # Core's CheckLockTime on RV64

  Checked claims:
  * `lockTimeBody`: the function returns the answer of the reference and
    changes only its own stack.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Spend (lockTimeAnswer)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)
open X86 (StackReads.foreign StackReads.eight)

set_option maxRecDepth 65536

variable {p : Permissions} {m base : Memory} {sp obj num tx rows back cell guard : Word}
  {r g : Nat → Word} {i : Nat} {version lock sequence : BitVec 32} {v : Int} {bit : Bool}

/-- The slots are a part of the stack below the frame of the caller. -/
theorem timelockPart :
    ∀ q ∈ spots sp timelockSlots, Part q (sp - BitVec.ofNat 64 65776, 67520) := by
  refine List.forall_mem_singleton.mpr ?_
  have fit : (65744#64 : Word).toNat + 32 ≤ 67520 := by decide
  have := Part.at_ (s := (sp - BitVec.ofNat 64 65776, 67520)) (65744#64) 32 fit
  rwa [show sp - BitVec.ofNat 64 65776 + 65744#64 = sp + 18446744073709551584#64 by
    bv_omega] at this

/-- The table entry of the stack guard, relative to the function. -/
private theorem lockGuard : coreRV64CheckLockTimeBase + 7036772#64 = guardSlot := by decide

/-- The epilogue keeps the answer. -/
private theorem lockTimeLeave (code : TimelockCode p m) (room : Room p 65776 1744 0 sp)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 65776) 67520 cell guard)
    (top : r 2 = sp + 18446744073709551584#64) (even : back.toNat % 2 = 0)
    (link : readLE m (sp + 18446744073709551608#64) 8 = back)
    (kept_ : readLE m (sp + 18446744073709551592#64) 8 = guard) (r12 : r 12 = cell)
    (keep : Changes (spots sp timelockSlots) base m) (top' : g 2 = sp)
    (kept : ∀ j ∈ saved, r j = g j) (answer : r 10 = if bit then 1#64 else 0#64) :
    CheckedArrives p ⟨coreRV64CheckLockTimeBase + 48, r, m⟩ (TimelockDone sp back g base bit) := by
  have linked := (code .lockTime).1
  have ex := (code .lockTime).2
  simp only [Timelock.base, Timelock.image] at linked ex
  have g2 := seen.read
  have value := seen.value
  rv_steps 2 linked ex room [top, r12, link, kept_, value, BitVec.xor_self, bne,
    beq_self_eq_true]
  refine ⟨_, .refl, even_link even, ?_, keep, answer⟩
  simp only [saved, List.forall_mem_cons] at kept
  simp [saved, put_apply, *]

/-- The code clears the sign extension of a 32-bit value. -/
theorem widened (x : BitVec 32) : (BitVec.signExtend 64 x : Word) <<< 32 >>> 32 =
    x.zeroExtend 64 := by bv_decide

/-- A 32-bit number is not negative as a signed word. -/
theorem widened_signed (x : BitVec 32) : (x.zeroExtend 64 : Word).toInt = x.toNat := by
  rw [BitVec.toInt_eq_toNat_cond]
  have := x.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  omega

/-- The code adds one to the sequence and compares with zero. -/
private theorem final_test (s : BitVec 32) :
    (if 0 < (BitVec.signExtend 64 s + 1#64 : Word).toNat then 1#64 else (0#64 : Word)) =
      if (s != 4294967295#32) = true then 1#64 else 0#64 := by
  have : (0#64 : Word) < BitVec.signExtend 64 s + 1#64 ↔ (s != 4294967295#32) = true := by
    bv_decide
  rw [BitVec.lt_def] at this
  exact if_congr this rfl rfl

/-- The unsigned comparison with a constant below the sign bit. -/
private theorem kind_test (x : BitVec 32) :
    decide (499999999 < (BitVec.signExtend 64 x : Word).toNat) =
      !decide (x.toNat ≤ 499999999) := by
  have : ((499999999#64 : Word) < BitVec.signExtend 64 x) ↔ ¬x ≤ 499999999#32 := by bv_decide
  rw [BitVec.lt_def, BitVec.le_def] at this
  rw [← decide_not]
  exact decide_eq_decide.mpr this

/-- Both values are of the same kind. The code compares the operand with the
lock time and tests the sequence. -/
private theorem lockTimeRest {Q : State → Prop} (code : TimelockCode p m)
    (reads : TimelockReads p m obj tx rows num i version lock sequence v)
    (kind : (decide (lock.toNat ≤ 499999999) == decide (v ≤ 499999999)) = true)
    (r16 : r 16 = tx) (r14 : r 14 = obj) (r11 : r 11 = BitVec.ofInt 64 v)
    (r13 : r 13 = BitVec.signExtend 64 lock)
    (done : ∀ {g : Nat → Word} (bit : Bool), lockTimeAnswer lock sequence v = bit →
      (∀ j ∈ 2 :: 12 :: saved, g j = r j) → g 10 = (if bit then 1#64 else 0#64) →
      CheckedArrives p ⟨coreRV64CheckLockTimeBase + 48, g, m⟩ Q) :
    CheckedArrives p ⟨coreRV64CheckLockTimeBase + 68, r, m⟩ Q := by
  have linked := (code .lockTime).1
  have ex := (code .lockTime).2
  simp only [Timelock.base, Timelock.image] at linked ex
  have o20 := field_access reads.objRead reads.objEven 20#64 4 (by decide) (by decide)
  have t0 := first_access reads.txRead reads.txEven 8 (by decide) (by decide)
  have rr := reads.rowRead
  have cond : decide ((BitVec.zeroExtend 64 lock : Word).toInt < (BitVec.ofInt 64 v).toInt) =
      decide ((lock.toNat : Int) < v) := by rw [reads.signed, widened_signed]
  rv_steps 1 linked ex linked [r16, r14, r11, r13, widened, cond]
  by_cases c : (lock.toNat : Int) < v
  · simp only [c, decide_true, ↓reduceIte]
    exact done false (by simp [lockTimeAnswer, c]) (by simp [saved, put_apply]) rfl
  · simp only [c, decide_false, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 linked ex linked [r16, r14, r11, r13, reads.index, reads.rowsAt, timelock_row]
    refine ⟨by simpa only [BitVec.add_assoc] using rr,
      done (sequence != 4294967295#32) (by rw [lockTimeAnswer, kind, decide_eq_true (by omega)]
                                           rfl) (by simp [saved, put_apply]) ?_⟩
    simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte]
    rw [← BitVec.add_assoc, reads.sequenceAt]
    exact final_test sequence

/-- The function returns the answer of the reference. -/
theorem lockTimeBody (code : TimelockCode p m) (room : Room p 65776 1744 0 sp)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 65776) 67520 cell guard)
    (top : r 2 = sp) (link : r 1 = back) (even : back.toNat % 2 = 0)
    (checker : r 10 = obj) (from_ : r 11 = num)
    (reads : TimelockReads p m obj tx rows num i version lock sequence v)
    (one : Clear (spots sp timelockSlots) obj 40) (two : Clear (spots sp timelockSlots) tx 56)
    (three : Clear (spots sp timelockSlots) (rows + word (104 * i) + 72#64) 4)
    (four : Clear (spots sp timelockSlots) num 8) :
    CheckedArrives p ⟨coreRV64CheckLockTimeBase, r, m⟩
      (TimelockDone sp back r m (lockTimeAnswer lock sequence v)) := by
  have linked := (code .lockTime).1
  have ex := (code .lockTime).2
  simp only [Timelock.base, Timelock.image] at linked ex
  rw [show coreRV64CheckLockTimeBase = coreRV64CheckLockTimeBase + 0 by decide]
  have o8 := field_access reads.objRead reads.objEven 8#64 8 (by decide) (by decide)
  have g1 := seen.slotRead
  have g2 := seen.read
  have t52 := field_access reads.txRead reads.txEven 52#64 4 (by decide) (by decide)
  have nr := reads.numRead
  rv_steps 1 linked ex room [top, link, checker, from_, reads.txAt, lockGuard, seen.slot,
    seen.value]
  have keep : Changes (spots sp timelockSlots) m
      (storeLE 8 m (sp + 18446744073709551592#64) guard) :=
    .store (off := 8) (List.mem_singleton_self _) (by decide)
      (by rw [BitVec.add_assoc]; exact congrArg (sp + ·) (by decide)) _ _
  rv_steps 1 linked ex room [top, link, (reads.changes keep one two three four).lockAt]
  replace keep : Changes (spots sp timelockSlots) m (storeLE 8 (storeLE 8 m
      (sp + 18446744073709551592#64) guard) (sp + 18446744073709551608#64) back) :=
    keep.trans (.store (off := 24) (List.mem_singleton_self _) (by decide)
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
  have limit : decide ((BitVec.ofInt 64 v).toInt ≤ (499999999#64 : Word).toInt) =
      decide (v ≤ 499999999) := by rw [reads.signed]; rfl
  have done {g : Nat → Word} (bit : Bool) (same : lockTimeAnswer lock sequence v = bit)
      (top_ : g 2 = sp + 18446744073709551584#64) (g12 : g 12 = cell)
      (kept : ∀ j ∈ saved, g j = r j) (answer : g 10 = if bit then 1#64 else 0#64) :
      CheckedArrives p ⟨coreRV64CheckLockTimeBase + 48, g, heap⟩
        (TimelockDone sp back r m (lockTimeAnswer lock sequence v)) :=
    same ▸ lockTimeLeave code' room seen' top_ even linkAt guardAt g12 keep top kept answer
  rv_steps 1 linked ex room [from_, reads'.number, kind_test]
  have rest (kind : (decide (lock.toNat ≤ 499999999) == decide (v ≤ 499999999)) = true)
      {h : Nat → Word} (r16 : h 16 = tx) (r14 : h 14 = obj) (r11 : h 11 = BitVec.ofInt 64 v)
      (r13 : h 13 = BitVec.signExtend 64 lock) (top_ : h 2 = sp + 18446744073709551584#64)
      (h12 : h 12 = cell) (kept : ∀ j ∈ saved, h j = r j) :
      CheckedArrives p ⟨coreRV64CheckLockTimeBase + 68, h, heap⟩
        (TimelockDone sp back r m (lockTimeAnswer lock sequence v)) :=
    lockTimeRest code' reads' kind r16 r14 r11 r13 fun bit same keep answer =>
      done bit same ((keep 2 (by simp)).trans top_) ((keep 12 (by simp)).trans h12)
        (fun j mem => (keep j (by simp [mem])).trans (kept j mem)) answer
  by_cases a : lock.toNat ≤ 499999999 <;> by_cases b : v ≤ 499999999
  · simp only [a, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 linked ex room [limit, b, decide_true, ↓reduceIte]
    exact rest (by simp [a, b]) rfl checker rfl rfl rfl rfl (by simp [saved, put_apply])
  · simp only [a, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 linked ex room [limit, b, decide_false, Bool.false_eq_true, ↓reduceIte] 48
    exact done false (by simp [lockTimeAnswer, a, b]) rfl rfl (by simp [saved, put_apply]) rfl
  · simp only [a, decide_false, Bool.not_false, ↓reduceIte]
    rv_steps 1 linked ex room [limit, b, decide_true, ↓reduceIte]
    exact done false (by simp [lockTimeAnswer, a, b]) rfl rfl (by simp [saved, put_apply]) rfl
  · simp only [a, decide_false, Bool.not_false, ↓reduceIte]
    rv_steps 1 linked ex room [limit, b, decide_false, Bool.false_eq_true, ↓reduceIte] 68
    exact rest (by simp [a, b]) rfl checker rfl rfl rfl rfl (by simp [saved, put_apply])

end BtcLean.Impl.ISA.RV64.CoreEval
