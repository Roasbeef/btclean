import BtcLean.Impl.ISA.RV64.TimeBlocks
import BtcLean.Impl.ISA.Timelock

/-!
  # The code of btcd's OP_CHECKLOCKTIMEVERIFY on RV64

  Checked claims:
  * The function has the shape of a timelock opcode with the check of the
    Script rule.
-/

namespace BtcLean.Impl.ISA.RV64.LockTime

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.RV64.Arithmetic BtcLean.Impl.ISA.RV64.Timelock
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions}

/-- The error of a negative number. -/
theorem negative
    (run : TextAccess p btcdRV64OpCheckLockTimeVerifyBase btcdRV64OpCheckLockTimeVerify.size)
    {r : Nat → Word} {m : Memory} {f : Word}
    (image : Mapped btcdRV64OpCheckLockTimeVerifyBase btcdRV64OpCheckLockTimeVerify m)
    (stack : r 2 = f) (write : Span p.writable f 120) (align : f.toNat % 8 = 0) :
    Refuses p btcdRV64OpCheckLockTimeVerifyBase [268, 316, 404, 486] 48
      ⟨btcdRV64OpCheckLockTimeVerifyBase + word 452, r, m⟩ := by
  refine ⟨56, ?_, 18, 486, by decide, ?_⟩
  rotate_left
  · time_error btcdRV64OpCheckLockTimeVerify btcdRV64OpCheckLockTimeVerifyBase 452 34

/-- The error of a number that is larger than the lock time. -/
theorem later
    (run : TextAccess p btcdRV64OpCheckLockTimeVerifyBase btcdRV64OpCheckLockTimeVerify.size)
    {r : Nat → Word} {m : Memory} {f : Word}
    (image : Mapped btcdRV64OpCheckLockTimeVerifyBase btcdRV64OpCheckLockTimeVerify m)
    (stack : r 2 = f) (write : Span p.writable f 120) (align : f.toNat % 8 = 0) :
    Refuses p btcdRV64OpCheckLockTimeVerifyBase [268, 316, 404, 486] 48
      ⟨btcdRV64OpCheckLockTimeVerifyBase + word 232, r, m⟩ := by
  refine ⟨57, ?_, 87, 268, by decide, ?_⟩
  rotate_left
  · time_error btcdRV64OpCheckLockTimeVerify btcdRV64OpCheckLockTimeVerifyBase 232 36

/-- The error of a time compared with a block height. -/
theorem mixed
    (run : TextAccess p btcdRV64OpCheckLockTimeVerifyBase btcdRV64OpCheckLockTimeVerify.size)
    {r : Nat → Word} {m : Memory} {f : Word}
    (image : Mapped btcdRV64OpCheckLockTimeVerifyBase btcdRV64OpCheckLockTimeVerify m)
    (stack : r 2 = f) (write : Span p.writable f 120) (align : f.toNat % 8 = 0) :
    Refuses p btcdRV64OpCheckLockTimeVerifyBase [268, 316, 404, 486] 48
      ⟨btcdRV64OpCheckLockTimeVerifyBase + word 282, r, m⟩ := by
  refine ⟨57, ?_, 25, 316, by decide, ?_⟩
  rotate_left
  · time_error btcdRV64OpCheckLockTimeVerify btcdRV64OpCheckLockTimeVerifyBase 282 34

/-- The error of an input with the last sequence number. -/
theorem final
    (run : TextAccess p btcdRV64OpCheckLockTimeVerifyBase btcdRV64OpCheckLockTimeVerify.size)
    {r : Nat → Word} {m : Memory} {f : Word}
    (image : Mapped btcdRV64OpCheckLockTimeVerifyBase btcdRV64OpCheckLockTimeVerify m)
    (stack : r 2 = f) (write : Span p.writable f 120) (align : f.toNat % 8 = 0) :
    Refuses p btcdRV64OpCheckLockTimeVerifyBase [268, 316, 404, 486] 48
      ⟨btcdRV64OpCheckLockTimeVerifyBase + word 370, r, m⟩ := by
  refine ⟨57, ?_, 30, 404, by decide, ?_⟩
  rotate_left
  · time_error btcdRV64OpCheckLockTimeVerify btcdRV64OpCheckLockTimeVerifyBase 370 34

/-- Return the error that comes back to the offset 268. -/
theorem back268
    (run : TextAccess p btcdRV64OpCheckLockTimeVerifyBase btcdRV64OpCheckLockTimeVerify.size)
    {r : Nat → Word} {m : Memory} {f link : Word}
    (image : Mapped btcdRV64OpCheckLockTimeVerifyBase btcdRV64OpCheckLockTimeVerify m)
    (stack : r 2 = f) (home : readLE m f 8 = link) (even : link &&& ~~~1 = link)
    (read : Span p.readable f 120) (align : f.toNat % 8 = 0) :
    Leaves p f 72 link (· ≠ 0) ⟨btcdRV64OpCheckLockTimeVerifyBase + word 268, r, m⟩ := by
  subst home
  numeric_piece btcdRV64OpCheckLockTimeVerify btcdRV64OpCheckLockTimeVerifyBase 268 184
  rw [stack]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rv_block mapped
  rw [ite_eq_left (by subst eq; decide)]
  rv_block mapped
  time_return

/-- Return the error that comes back to the offset 316. -/
theorem back316
    (run : TextAccess p btcdRV64OpCheckLockTimeVerifyBase btcdRV64OpCheckLockTimeVerify.size)
    {r : Nat → Word} {m : Memory} {f link : Word}
    (image : Mapped btcdRV64OpCheckLockTimeVerifyBase btcdRV64OpCheckLockTimeVerify m)
    (stack : r 2 = f) (home : readLE m f 8 = link) (even : link &&& ~~~1 = link)
    (read : Span p.readable f 120) (align : f.toNat % 8 = 0) :
    Leaves p f 72 link (· ≠ 0) ⟨btcdRV64OpCheckLockTimeVerifyBase + word 316, r, m⟩ := by
  subst home
  numeric_piece btcdRV64OpCheckLockTimeVerify btcdRV64OpCheckLockTimeVerifyBase 316 136
  rw [stack]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by subst eq; decide)]
  rv_block mapped
  time_return

/-- Return the error that comes back to the offset 404. -/
theorem back404
    (run : TextAccess p btcdRV64OpCheckLockTimeVerifyBase btcdRV64OpCheckLockTimeVerify.size)
    {r : Nat → Word} {m : Memory} {f link : Word}
    (image : Mapped btcdRV64OpCheckLockTimeVerifyBase btcdRV64OpCheckLockTimeVerify m)
    (stack : r 2 = f) (home : readLE m f 8 = link) (even : link &&& ~~~1 = link)
    (read : Span p.readable f 120) (align : f.toNat % 8 = 0) :
    Leaves p f 72 link (· ≠ 0) ⟨btcdRV64OpCheckLockTimeVerifyBase + word 404, r, m⟩ := by
  subst home
  numeric_piece btcdRV64OpCheckLockTimeVerify btcdRV64OpCheckLockTimeVerifyBase 404 20
  time_return

/-- Return the error that comes back to the offset 486. -/
theorem back486
    (run : TextAccess p btcdRV64OpCheckLockTimeVerifyBase btcdRV64OpCheckLockTimeVerify.size)
    {r : Nat → Word} {m : Memory} {f link : Word}
    (image : Mapped btcdRV64OpCheckLockTimeVerifyBase btcdRV64OpCheckLockTimeVerify m)
    (stack : r 2 = f) (home : readLE m f 8 = link) (even : link &&& ~~~1 = link)
    (read : Span p.readable f 120) (align : f.toNat % 8 = 0) :
    Leaves p f 72 link (· ≠ 0) ⟨btcdRV64OpCheckLockTimeVerifyBase + word 486, r, m⟩ := by
  subst home
  numeric_piece btcdRV64OpCheckLockTimeVerify btcdRV64OpCheckLockTimeVerifyBase 486 20
  time_return

/-- Return nil. -/
theorem nil
    (run : TextAccess p btcdRV64OpCheckLockTimeVerifyBase btcdRV64OpCheckLockTimeVerify.size)
    {r : Nat → Word} {m : Memory} {f link : Word}
    (image : Mapped btcdRV64OpCheckLockTimeVerifyBase btcdRV64OpCheckLockTimeVerify m)
    (stack : r 2 = f) (home : readLE m f 8 = link) (even : link &&& ~~~1 = link)
    (read : Span p.readable f 120) (align : f.toNat % 8 = 0) :
    Leaves p f 72 link (· = 0) ⟨btcdRV64OpCheckLockTimeVerifyBase + word 424, r, m⟩ := by
  subst home
  numeric_piece btcdRV64OpCheckLockTimeVerify btcdRV64OpCheckLockTimeVerifyBase 424 14
  time_return

set_option hygiene false in
/-- End the comparison of two numbers of the same type. -/
macro (name := lockOrder) "lock_order" : tactic => `(tactic| (
  simp only [decide_eq_true_eq]
  split
  all_goals
    refine ⟨_, .refl, rfl, stack, rfl, rfl, ?_⟩
    subst eq
    rw [ite_eq_left (by omega)]
    first
    | (rw [ite_eq_left (by omega)]
       rfl)
    | (rw [ite_eq_right (by omega)]
       rfl)))

/-- The comparison of the number with the lock time of the transaction. -/
theorem order
    (run : TextAccess p btcdRV64OpCheckLockTimeVerifyBase btcdRV64OpCheckLockTimeVerify.size)
    {r : Nat → Word} {m : Memory} {f vm : Word} {i lock version sequence : Nat} {n : Int}
   
    (image : Mapped btcdRV64OpCheckLockTimeVerifyBase btcdRV64OpCheckLockTimeVerify m)
    (stack : r 2 = f) (fine : r 11 = 0) (value : r 10 = BitVec.ofInt 64 n)
    (small : n.natAbs < 2 ^ 39) (high : 0 ≤ n) (own : readLE m (f + word 112) 8 = vm)
    (words : TimeWords p m vm i lock version sequence) (read : Span p.readable f 120)
    (align : f.toNat % 8 = 0) :
    CheckedArrives p ⟨btcdRV64OpCheckLockTimeVerifyBase + word 182, r, m⟩ (fun t =>
      t.regs 5 = vm ∧ t.regs 2 = f ∧ t.regs 27 = r 27 ∧
      t.mem = m ∧ t.pc = btcdRV64OpCheckLockTimeVerifyBase +
        (if (lock < 500000000 ∧ n < 500000000) ∨ (500000000 ≤ lock ∧ 500000000 ≤ n) then
          (if n ≤ lock then word 224 else word 232) else word 282)) := by
  have ten : (r 10).toInt = n := by rw [value, toInt_small (by omega)]
  have six : (word lock).toInt = lock := toInt_word (by have := words.lock.2.2; omega)
  numeric_piece btcdRV64OpCheckLockTimeVerify btcdRV64OpCheckLockTimeVerifyBase 182 42
  rw [fine, ite_eq_right (by decide)]
  rv_block mapped
  rw [ten, ite_eq_right (by simpa using high)]
  rv_block mapped
  rw [stack]
  replace own : readLE m (f + 112) 8 = vm := own
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [own]
  refine ⟨words.lock.1, ?_⟩
  have seven : (BitVec.signExtend 64 (BitVec.truncate 32 ((499998720 : Word) + 1280))).toInt =
      500000000 := by decide
  rw [words.lock.2.1, six, seven]
  simp only [decide_eq_true_eq]
  split
  · rv_block mapped
    rw [ten, seven]
    simp only [decide_eq_true_eq]
    split
    · refine ⟨_, .refl, rfl, stack, rfl, rfl, ?_⟩
      subst eq
      rw [ite_eq_right (by omega)]
      rfl
    · rv_block mapped
      rw [ten, six]
      lock_order
  · rename_i early
    rv_block mapped
    rw [ten, seven]
    simp only [decide_eq_true_eq]
    split
    · rv_block mapped
      rw [ten, six]
      lock_order
    · rv_block mapped
      rw [six, seven, ite_eq_left (by simpa using early)]
      refine ⟨_, .refl, rfl, stack, rfl, rfl, ?_⟩
      subst eq
      rw [ite_eq_right (by omega)]
      rfl

/-- The test of the sequence number of the input. -/
theorem tail
    (run : TextAccess p btcdRV64OpCheckLockTimeVerifyBase btcdRV64OpCheckLockTimeVerify.size)
    {r : Nat → Word} {m : Memory} {vm : Word} {i lock version sequence : Nat}
    (image : Mapped btcdRV64OpCheckLockTimeVerifyBase btcdRV64OpCheckLockTimeVerify m)
    (five : r 5 = vm) (words : TimeWords p m vm i lock version sequence) :
    CheckedArrives p ⟨btcdRV64OpCheckLockTimeVerifyBase + word 224, r, m⟩ (fun t =>
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧ t.pc = btcdRV64OpCheckLockTimeVerifyBase +
        (if sequence = 0xffffffff then word 370 else word 424)) := by
  subst five
  numeric_piece btcdRV64OpCheckLockTimeVerify btcdRV64OpCheckLockTimeVerifyBase 224 146
  rv_block mapped
  rv_block mapped
  refine ⟨words.count.1, words.index.1, ?_⟩
  rw [words.index.2, ite_eq_right (by
    have := words.count.2
    simp only [decide_eq_true_eq, word, BitVec.toNat_ofNat]
    omega)]
  rv_block mapped
  rw [shift_eight]
  refine ⟨words.table, words.entry, words.sequence.1, ?_⟩
  change CheckedArrives p ⟨if (readLE m (Spend.TxRead.entry m (r 5 + 16) i + 88) 4 != _) = true
    then _ else _, _, _⟩ _
  rw [words.sequence.2.1]
  have small := words.sequence.2.2
  subst eq
  by_cases last : sequence = 0xffffffff
  · subst last
    rw [ite_eq_right (by decide)]
    exact ⟨_, .refl, rfl, rfl, rfl, rfl⟩
  · rw [ite_eq_left (by
      rw [bne_iff_ne]
      intro same
      have := congrArg BitVec.toNat same
      rw [word, BitVec.toNat_ofNat, show ((-1 : Word) >>> 32).toNat = 0xffffffff by decide] at this
      omega)]
    exact ⟨_, .refl, rfl, rfl, rfl, by rw [ite_eq_right last]; rfl⟩

/-- The code of OP_CHECKLOCKTIMEVERIFY. -/
theorem code
    (run : TextAccess p btcdRV64OpCheckLockTimeVerifyBase btcdRV64OpCheckLockTimeVerify.size) :
    TimeCode p btcdRV64OpCheckLockTimeVerifyBase btcdRV64OpCheckLockTimeVerify 8 lockPasses 534
      [268, 316, 404, 486] where
  start := by time_start btcdRV64OpCheckLockTimeVerify btcdRV64OpCheckLockTimeVerifyBase
  skip := by time_skip btcdRV64OpCheckLockTimeVerify btcdRV64OpCheckLockTimeVerifyBase 534
  keep := by time_keep btcdRV64OpCheckLockTimeVerify btcdRV64OpCheckLockTimeVerifyBase
  empty := by time_empty btcdRV64OpCheckLockTimeVerify btcdRV64OpCheckLockTimeVerifyBase
  peek := by time_peek btcdRV64OpCheckLockTimeVerify btcdRV64OpCheckLockTimeVerifyBase
  missing := by time_missing btcdRV64OpCheckLockTimeVerify btcdRV64OpCheckLockTimeVerifyBase 390
  bad := by time_bad btcdRV64OpCheckLockTimeVerify btcdRV64OpCheckLockTimeVerifyBase 338
  negative := by
    intro r m f n image stack fine value small low read write align
    refine .after ?_
    numeric_piece btcdRV64OpCheckLockTimeVerify btcdRV64OpCheckLockTimeVerifyBase 182 8
    rw [fine, ite_eq_right (by decide)]
    rv_block mapped
    rw [value, toInt_small (by omega), ite_eq_left (by simpa using low)]
    subst eq
    exact ⟨_, .refl, rfl, rfl, rfl, negative run image stack write align⟩
  accept := by
    intro r m f vm link n i lock version sequence image stack fine value small high own words pass
      home even read align
    simp only [lockPasses, decide_eq_true_eq] at pass
    refine .after (CheckedArrives.next
      (order run image stack fine value small high own words read align)
      fun ⟨pc1, r1, m1⟩ ⟨five, sp1, g1, mem1, at1⟩ => ?_)
    dsimp only at five sp1 g1 mem1 at1
    subst mem1
    rw [ite_eq_left pass.1, ite_eq_left pass.2.1] at at1
    subst at1
    refine CheckedArrives.next (tail run image five words)
      fun ⟨pc2, r2, m2⟩ ⟨sp2, g2, mem2, at2⟩ => ?_
    dsimp only at sp2 g2 mem2 at2
    subst mem2
    rw [ite_eq_right pass.2.2] at at2
    subst at2
    exact ⟨_, .refl, g2.trans g1, rfl, nil run image (sp2.trans sp1) home even read align⟩
  refuse := by
    intro r m f vm n i lock version sequence image stack fine value small high own words pass read
      write align
    simp only [lockPasses, decide_eq_false_iff_not] at pass
    refine .after (CheckedArrives.next
      (order run image stack fine value small high own words read align)
      fun ⟨pc1, r1, m1⟩ ⟨five, sp1, g1, mem1, at1⟩ => ?_)
    dsimp only at five sp1 g1 mem1 at1
    subst mem1
    split at at1
    · split at at1
      · subst at1
        refine CheckedArrives.next (tail run image five words)
          fun ⟨pc2, r2, m2⟩ ⟨sp2, g2, mem2, at2⟩ => ?_
        dsimp only at sp2 g2 mem2 at2
        subst mem2
        rw [ite_eq_left (by tauto)] at at2
        subst at2
        exact ⟨_, .refl, (sp2.trans sp1).trans stack.symm, g2.trans g1, rfl,
          final run image (sp2.trans sp1) write align⟩
      · subst at1
        exact ⟨_, .refl, sp1.trans stack.symm, g1, rfl, later run image sp1 write align⟩
    · subst at1
      exact ⟨_, .refl, sp1.trans stack.symm, g1, rfl, mixed run image sp1 write align⟩
  refused := by
    intro e r m f link mem image stack home even read align
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact back268 run image stack home even read align
    · exact back316 run image stack home even read align
    · exact back404 run image stack home even read align
    · exact back486 run image stack home even read align
  even := by constructor <;> decide

end BtcLean.Impl.ISA.RV64.LockTime
