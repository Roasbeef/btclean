import BtcLean.Impl.ISA.RV64.TimeBlocks
import BtcLean.Impl.ISA.Timelock

/-!
  # The code of btcd's OP_CHECKSEQUENCEVERIFY on RV64

  Checked claims:
  * The function has the shape of a timelock opcode with the check of the
    Script rule.
-/

namespace BtcLean.Impl.ISA.RV64.Sequence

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
    (run : TextAccess p btcdRV64OpCheckSequenceVerifyBase btcdRV64OpCheckSequenceVerify.size)
    {r : Nat → Word} {m : Memory} {f : Word}
    (image : Mapped btcdRV64OpCheckSequenceVerifyBase btcdRV64OpCheckSequenceVerify m)
    (stack : r 2 = f) (write : Span p.writable f 120) (align : f.toNat % 8 = 0) :
    Refuses p btcdRV64OpCheckSequenceVerifyBase [340, 386, 444, 498, 566] 48
      ⟨btcdRV64OpCheckSequenceVerifyBase + word 532, r, m⟩ := by
  refine ⟨56, ?_, 17, 566, by decide, ?_⟩
  rotate_left
  · time_error btcdRV64OpCheckSequenceVerify btcdRV64OpCheckSequenceVerifyBase 532 34

/-- The error of a transaction with a version below 2. -/
theorem old
    (run : TextAccess p btcdRV64OpCheckSequenceVerifyBase btcdRV64OpCheckSequenceVerify.size)
    {r : Nat → Word} {m : Memory} {f : Word}
    (image : Mapped btcdRV64OpCheckSequenceVerifyBase btcdRV64OpCheckSequenceVerify m)
    (stack : r 2 = f) (write : Span p.writable f 120) (align : f.toNat % 8 = 0) :
    Refuses p btcdRV64OpCheckSequenceVerifyBase [340, 386, 444, 498, 566] 48
      ⟨btcdRV64OpCheckSequenceVerifyBase + word 464, r, m⟩ := by
  refine ⟨57, ?_, 27, 498, by decide, ?_⟩
  rotate_left
  · time_error btcdRV64OpCheckSequenceVerify btcdRV64OpCheckSequenceVerifyBase 464 34

/-- The error of an input that turns off relative lock times. -/
theorem never
    (run : TextAccess p btcdRV64OpCheckSequenceVerifyBase btcdRV64OpCheckSequenceVerify.size)
    {r : Nat → Word} {m : Memory} {f : Word}
    (image : Mapped btcdRV64OpCheckSequenceVerifyBase btcdRV64OpCheckSequenceVerify m)
    (stack : r 2 = f) (write : Span p.writable f 120) (align : f.toNat % 8 = 0) :
    Refuses p btcdRV64OpCheckSequenceVerifyBase [340, 386, 444, 498, 566] 48
      ⟨btcdRV64OpCheckSequenceVerifyBase + word 408, r, m⟩ := by
  refine ⟨57, ?_, 59, 444, by decide, ?_⟩
  rotate_left
  · time_error btcdRV64OpCheckSequenceVerify btcdRV64OpCheckSequenceVerifyBase 408 36

/-- The error of a number that is larger than the sequence number. -/
theorem later
    (run : TextAccess p btcdRV64OpCheckSequenceVerifyBase btcdRV64OpCheckSequenceVerify.size)
    {r : Nat → Word} {m : Memory} {f : Word}
    (image : Mapped btcdRV64OpCheckSequenceVerifyBase btcdRV64OpCheckSequenceVerify m)
    (stack : r 2 = f) (write : Span p.writable f 120) (align : f.toNat % 8 = 0) :
    Refuses p btcdRV64OpCheckSequenceVerifyBase [340, 386, 444, 498, 566] 48
      ⟨btcdRV64OpCheckSequenceVerifyBase + word 304, r, m⟩ := by
  refine ⟨57, ?_, 87, 340, by decide, ?_⟩
  rotate_left
  · time_error btcdRV64OpCheckSequenceVerify btcdRV64OpCheckSequenceVerifyBase 304 36

/-- The error of a time compared with a number of blocks. -/
theorem mixed
    (run : TextAccess p btcdRV64OpCheckSequenceVerifyBase btcdRV64OpCheckSequenceVerify.size)
    {r : Nat → Word} {m : Memory} {f : Word}
    (image : Mapped btcdRV64OpCheckSequenceVerifyBase btcdRV64OpCheckSequenceVerify m)
    (stack : r 2 = f) (write : Span p.writable f 120) (align : f.toNat % 8 = 0) :
    Refuses p btcdRV64OpCheckSequenceVerifyBase [340, 386, 444, 498, 566] 48
      ⟨btcdRV64OpCheckSequenceVerifyBase + word 352, r, m⟩ := by
  refine ⟨57, ?_, 25, 386, by decide, ?_⟩
  rotate_left
  · time_error btcdRV64OpCheckSequenceVerify btcdRV64OpCheckSequenceVerifyBase 352 34

/-- Return the error that comes back to the offset 340. -/
theorem back340
    (run : TextAccess p btcdRV64OpCheckSequenceVerifyBase btcdRV64OpCheckSequenceVerify.size)
    {r : Nat → Word} {m : Memory} {f link : Word}
    (image : Mapped btcdRV64OpCheckSequenceVerifyBase btcdRV64OpCheckSequenceVerify m)
    (stack : r 2 = f) (home : readLE m f 8 = link) (even : link &&& ~~~1 = link)
    (read : Span p.readable f 120) (align : f.toNat % 8 = 0) :
    Leaves p f 72 link (· ≠ 0) ⟨btcdRV64OpCheckSequenceVerifyBase + word 340, r, m⟩ := by
  subst home
  numeric_piece btcdRV64OpCheckSequenceVerify btcdRV64OpCheckSequenceVerifyBase 340 68
  rv_block mapped
  time_return

/-- Return the error that comes back to the offset 386. -/
theorem back386
    (run : TextAccess p btcdRV64OpCheckSequenceVerifyBase btcdRV64OpCheckSequenceVerify.size)
    {r : Nat → Word} {m : Memory} {f link : Word}
    (image : Mapped btcdRV64OpCheckSequenceVerifyBase btcdRV64OpCheckSequenceVerify m)
    (stack : r 2 = f) (home : readLE m f 8 = link) (even : link &&& ~~~1 = link)
    (read : Span p.readable f 120) (align : f.toNat % 8 = 0) :
    Leaves p f 72 link (· ≠ 0) ⟨btcdRV64OpCheckSequenceVerifyBase + word 386, r, m⟩ := by
  subst home
  numeric_piece btcdRV64OpCheckSequenceVerify btcdRV64OpCheckSequenceVerifyBase 386 22
  time_return

/-- Return the error that comes back to the offset 444. -/
theorem back444
    (run : TextAccess p btcdRV64OpCheckSequenceVerifyBase btcdRV64OpCheckSequenceVerify.size)
    {r : Nat → Word} {m : Memory} {f link : Word}
    (image : Mapped btcdRV64OpCheckSequenceVerifyBase btcdRV64OpCheckSequenceVerify m)
    (stack : r 2 = f) (home : readLE m f 8 = link) (even : link &&& ~~~1 = link)
    (read : Span p.readable f 120) (align : f.toNat % 8 = 0) :
    Leaves p f 72 link (· ≠ 0) ⟨btcdRV64OpCheckSequenceVerifyBase + word 444, r, m⟩ := by
  subst home
  numeric_piece btcdRV64OpCheckSequenceVerify btcdRV64OpCheckSequenceVerifyBase 444 20
  time_return

/-- Return the error that comes back to the offset 498. -/
theorem back498
    (run : TextAccess p btcdRV64OpCheckSequenceVerifyBase btcdRV64OpCheckSequenceVerify.size)
    {r : Nat → Word} {m : Memory} {f link : Word}
    (image : Mapped btcdRV64OpCheckSequenceVerifyBase btcdRV64OpCheckSequenceVerify m)
    (stack : r 2 = f) (home : readLE m f 8 = link) (even : link &&& ~~~1 = link)
    (read : Span p.readable f 120) (align : f.toNat % 8 = 0) :
    Leaves p f 72 link (· ≠ 0) ⟨btcdRV64OpCheckSequenceVerifyBase + word 498, r, m⟩ := by
  subst home
  numeric_piece btcdRV64OpCheckSequenceVerify btcdRV64OpCheckSequenceVerifyBase 498 20
  time_return

/-- Return the error that comes back to the offset 566. -/
theorem back566
    (run : TextAccess p btcdRV64OpCheckSequenceVerifyBase btcdRV64OpCheckSequenceVerify.size)
    {r : Nat → Word} {m : Memory} {f link : Word}
    (image : Mapped btcdRV64OpCheckSequenceVerifyBase btcdRV64OpCheckSequenceVerify m)
    (stack : r 2 = f) (home : readLE m f 8 = link) (even : link &&& ~~~1 = link)
    (read : Span p.readable f 120) (align : f.toNat % 8 = 0) :
    Leaves p f 72 link (· ≠ 0) ⟨btcdRV64OpCheckSequenceVerifyBase + word 566, r, m⟩ := by
  subst home
  numeric_piece btcdRV64OpCheckSequenceVerify btcdRV64OpCheckSequenceVerifyBase 566 20
  time_return

/-- Return nil for a number that turns off the check. -/
theorem early
    (run : TextAccess p btcdRV64OpCheckSequenceVerifyBase btcdRV64OpCheckSequenceVerify.size)
    {r : Nat → Word} {m : Memory} {f link : Word}
    (image : Mapped btcdRV64OpCheckSequenceVerifyBase btcdRV64OpCheckSequenceVerify m)
    (stack : r 2 = f) (home : readLE m f 8 = link) (even : link &&& ~~~1 = link)
    (read : Span p.readable f 120) (align : f.toNat % 8 = 0) :
    Leaves p f 72 link (· = 0) ⟨btcdRV64OpCheckSequenceVerifyBase + word 518, r, m⟩ := by
  subst home
  numeric_piece btcdRV64OpCheckSequenceVerify btcdRV64OpCheckSequenceVerifyBase 518 14
  time_return

/-- Return nil after the check. -/
theorem nil
    (run : TextAccess p btcdRV64OpCheckSequenceVerifyBase btcdRV64OpCheckSequenceVerify.size)
    {r : Nat → Word} {m : Memory} {f link : Word}
    (image : Mapped btcdRV64OpCheckSequenceVerifyBase btcdRV64OpCheckSequenceVerify m)
    (stack : r 2 = f) (home : readLE m f 8 = link) (even : link &&& ~~~1 = link)
    (read : Span p.readable f 120) (align : f.toNat % 8 = 0) :
    Leaves p f 72 link (· = 0) ⟨btcdRV64OpCheckSequenceVerifyBase + word 296, r, m⟩ := by
  subst home
  numeric_piece btcdRV64OpCheckSequenceVerify btcdRV64OpCheckSequenceVerifyBase 296 112
  rv_block mapped
  time_return

/-- The function tests bit 31 with a mask. -/
theorem bit_mask {k : Nat} : ((1 : Word) <<< 31 &&& word k != 0) = k.testBit 31 := by
  have test : (word k).getLsbD 31 = k.testBit 31 := by
    rw [word, BitVec.getLsbD_ofNat]
    rfl
  rw [← test]
  generalize word k = w
  bv_decide

/-- A mask of a number as a signed value. -/
theorem masked {k : Nat} (small : k < 2 ^ 64) (mask : Nat) (low : mask < 2 ^ 63) :
    (word k &&& word mask).toInt = (k &&& mask : Nat) := by
  have whole : word k &&& word mask = word (k &&& mask) := by
    apply BitVec.eq_of_toNat_eq
    have under : k &&& mask < 2 ^ 64 := Nat.lt_of_le_of_lt Nat.and_le_left small
    rw [BitVec.toNat_and, word, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt under]
  rw [whole, toInt_word (Nat.lt_of_le_of_lt Nat.and_le_right low)]

set_option hygiene false in
/-- End the comparison of two numbers of the same type. -/
macro (name := sequenceOrder) "sequence_order" : tactic => `(tactic| (
  simp only [decide_eq_true_eq]
  split
  all_goals
    refine ⟨_, .refl, stack, rfl, rfl, ?_⟩
    subst eq
    rw [ite_eq_left (by omega)]
    first
    | (rw [ite_eq_left (by omega)]
       rfl)
    | (rw [ite_eq_right (by omega)]
       rfl)))

/-- The comparison of the number with the sequence number of the input. -/
theorem order
    (run : TextAccess p btcdRV64OpCheckSequenceVerifyBase btcdRV64OpCheckSequenceVerify.size)
    {r : Nat → Word} {m : Memory} {f vm : Word} {i lock version sequence : Nat} {n : Int}
    (image : Mapped btcdRV64OpCheckSequenceVerifyBase btcdRV64OpCheckSequenceVerify m)
    (stack : r 2 = f) (fine : r 11 = 0) (value : r 10 = BitVec.ofInt 64 n)
    (small : n.natAbs < 2 ^ 39) (high : 0 ≤ n) (own : readLE m (f + word 112) 8 = vm)
    (words : TimeWords p m vm i lock version sequence) (read : Span p.readable f 120)
    (align : f.toNat % 8 = 0) :
    CheckedArrives p ⟨btcdRV64OpCheckSequenceVerifyBase + word 182, r, m⟩ (fun t =>
      t.regs 2 = f ∧ t.regs 27 = r 27 ∧ t.mem = m ∧ t.pc = btcdRV64OpCheckSequenceVerifyBase +
        (if n.toNat.testBit 31 then word 518 else if version < 2 then word 464 else
          if sequence.testBit 31 then word 408 else
          if (sequence &&& 0x40ffff < 0x400000 ∧ n.toNat &&& 0x40ffff < 0x400000) ∨
            (0x400000 ≤ sequence &&& 0x40ffff ∧ 0x400000 ≤ n.toNat &&& 0x40ffff) then
            (if n.toNat &&& 0x40ffff ≤ sequence &&& 0x40ffff then word 296 else word 304)
          else word 352)) := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le high
  have ten : r 10 = word k := by rw [value, word, BitVec.ofInt_natCast]
  rw [Int.toNat_natCast]
  replace small : k < 2 ^ 39 := by omega
  numeric_piece btcdRV64OpCheckSequenceVerify btcdRV64OpCheckSequenceVerifyBase 182 114
  rw [fine, ite_eq_right (by decide)]
  rv_block mapped
  rw [ten, toInt_word (by omega), ite_eq_right (by simp)]
  rv_block mapped
  rw [ten, bit_mask]
  by_cases off : k.testBit 31 = true
  · rw [ite_eq_left off, ite_eq_left off]
    refine ⟨_, .refl, stack, rfl, rfl, ?_⟩
    subst eq
    rfl
  rw [ite_eq_right off, ite_eq_right off]
  rv_block mapped
  rw [stack]
  replace own : readLE m (f + 112) 8 = vm := own
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [own]
  refine ⟨words.version.1, ?_⟩
  have whole : (word version).toNat = version := by
    have := words.version.2.2
    rw [word, BitVec.toNat_ofNat]
    omega
  rw [words.version.2.1, whole]
  by_cases old : version < 2
  · rw [ite_eq_left (by simpa using old), ite_eq_left old]
    refine ⟨_, .refl, stack, rfl, rfl, ?_⟩
    subst eq
    rfl
  rw [ite_eq_right (by simpa using old), ite_eq_right old]
  rv_block mapped
  refine ⟨words.count.1, words.index.1, ?_⟩
  rw [words.index.2, ite_eq_right (by
    have := words.count.2
    simp only [decide_eq_true_eq, word, BitVec.toNat_ofNat]
    omega)]
  rv_block mapped
  rw [shift_eight]
  refine ⟨words.table, words.entry, words.sequence.1, ?_⟩
  have found : readLE m (readLE m (readLE m (vm + 16) 8 + word (8 * i)) 8 + 88) 4 =
    word sequence := words.sequence.2.1
  rw [found, BitVec.and_comm (word sequence), bit_mask]
  by_cases never : sequence.testBit 31 = true
  · rw [ite_eq_left never, ite_eq_left never]
    refine ⟨_, .refl, stack, rfl, rfl, ?_⟩
    subst eq
    rfl
  rw [ite_eq_right never, ite_eq_right never]
  rv_block mapped
  have mask : BitVec.signExtend 64 (BitVec.truncate 32 ((4259840 : Word) + -1)) =
      word 0x40ffff := by decide
  have six := masked (k := sequence) (by have := words.sequence.2.2; omega) 0x40ffff (by decide)
  have five := masked (k := k) (by omega) 0x40ffff (by decide)
  have seven : (4194304 : Word).toInt = 0x400000 := by decide
  rw [← ten] at five
  rw [← mask] at five six
  generalize sequence &&& 0x40ffff = a at six
  generalize k &&& 0x40ffff = b at five
  rw [six, seven]
  simp only [decide_eq_true_eq]
  split
  · rv_block mapped
    rw [five, seven]
    simp only [decide_eq_true_eq]
    split
    · refine ⟨_, .refl, stack, rfl, rfl, ?_⟩
      subst eq
      rw [ite_eq_right (by omega)]
      rfl
    · rv_block mapped
      rw [five, six]
      sequence_order
  · rename_i early
    rv_block mapped
    rw [five, seven]
    simp only [decide_eq_true_eq]
    split
    · rv_block mapped
      rw [five, six]
      sequence_order
    · rv_block mapped
      rw [six, seven, ite_eq_left (by simpa using early)]
      refine ⟨_, .refl, stack, rfl, rfl, ?_⟩
      subst eq
      rw [ite_eq_right (by omega)]
      rfl

/-- The code of OP_CHECKSEQUENCEVERIFY. -/
theorem code
    (run : TextAccess p btcdRV64OpCheckSequenceVerifyBase btcdRV64OpCheckSequenceVerify.size) :
    TimeCode p btcdRV64OpCheckSequenceVerifyBase btcdRV64OpCheckSequenceVerify 16 sequencePasses 614
      [340, 386, 444, 498, 566] where
  start := by time_start btcdRV64OpCheckSequenceVerify btcdRV64OpCheckSequenceVerifyBase
  skip := by time_skip btcdRV64OpCheckSequenceVerify btcdRV64OpCheckSequenceVerifyBase 614
  keep := by time_keep btcdRV64OpCheckSequenceVerify btcdRV64OpCheckSequenceVerifyBase
  empty := by time_empty btcdRV64OpCheckSequenceVerify btcdRV64OpCheckSequenceVerifyBase
  peek := by time_peek btcdRV64OpCheckSequenceVerify btcdRV64OpCheckSequenceVerifyBase
  missing := by time_missing btcdRV64OpCheckSequenceVerify btcdRV64OpCheckSequenceVerifyBase 468
  bad := by time_bad btcdRV64OpCheckSequenceVerify btcdRV64OpCheckSequenceVerifyBase 418
  negative := by
    intro r m f n image stack fine value small low read write align
    refine .after ?_
    numeric_piece btcdRV64OpCheckSequenceVerify btcdRV64OpCheckSequenceVerifyBase 182 8
    rw [fine, ite_eq_right (by decide)]
    rv_block mapped
    rw [value, toInt_small (by omega), ite_eq_left (by simpa using low)]
    subst eq
    exact ⟨_, .refl, rfl, rfl, rfl, negative run image stack write align⟩
  accept := by
    intro r m f vm link n i lock version sequence image stack fine value small high own words pass
      home even read align
    simp only [sequencePasses, Bool.or_eq_true, decide_eq_true_eq] at pass
    refine .after (CheckedArrives.next
      (order run image stack fine value small high own words read align)
      fun ⟨pc1, r1, m1⟩ ⟨sp1, g1, mem1, at1⟩ => ?_)
    dsimp only at sp1 g1 mem1 at1
    subst mem1
    split at at1
    · subst at1
      exact ⟨_, .refl, g1, rfl, early run image sp1 home even read align⟩
    · rename_i on
      obtain ⟨new, live, same, less⟩ := pass.resolve_left on
      rw [ite_eq_right (by omega), ite_eq_right (by rw [live]; decide), ite_eq_left same,
        ite_eq_left less] at at1
      subst at1
      exact ⟨_, .refl, g1, rfl, nil run image sp1 home even read align⟩
  refuse := by
    intro r m f vm n i lock version sequence image stack fine value small high own words pass read
      write align
    simp only [sequencePasses, Bool.or_eq_false_iff, decide_eq_false_iff_not] at pass
    refine .after (CheckedArrives.next
      (order run image stack fine value small high own words read align)
      fun ⟨pc1, r1, m1⟩ ⟨sp1, g1, mem1, at1⟩ => ?_)
    dsimp only at sp1 g1 mem1 at1
    subst mem1
    rw [ite_eq_right (by rw [pass.1]; decide)] at at1
    have sp2 : r1 2 = r 2 := sp1.trans stack.symm
    split at at1
    · subst at1
      exact ⟨_, .refl, sp2, g1, rfl, old run image sp1 write align⟩
    split at at1
    · subst at1
      exact ⟨_, .refl, sp2, g1, rfl, never run image sp1 write align⟩
    rename_i new live
    split at at1
    · rename_i same
      rw [ite_eq_right fun less => pass.2 ⟨by omega, by simpa using live, same, less⟩] at at1
      subst at1
      exact ⟨_, .refl, sp2, g1, rfl, later run image sp1 write align⟩
    · subst at1
      exact ⟨_, .refl, sp2, g1, rfl, mixed run image sp1 write align⟩
  refused := by
    intro e r m f link mem image stack home even read align
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact back340 run image stack home even read align
    · exact back386 run image stack home even read align
    · exact back444 run image stack home even read align
    · exact back498 run image stack home even read align
    · exact back566 run image stack home even read align
  even := by constructor <;> decide

end BtcLean.Impl.ISA.RV64.Sequence
