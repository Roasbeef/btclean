import BtcLean.Impl.ISA.FramePuts
import BtcLean.Impl.ISA.MultisigImages
import BtcLean.Impl.ISA.RV64.FrameRun
import BtcLean.Impl.ISA.SignatureImages
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.TokenizerImages

/-!
  # The code of btcd's number parser on RV64

  The numeric opcodes give MakeScriptNum a limit of four bytes, and the
  timelock opcodes give it five. A longer item is a script error. Consensus
  does not require the minimal encoding, so that test is off.

  Checked claims:
  * Each piece of the parser makes the stated stores and continues at the
    stated address, for every item and both limits.
-/

namespace BtcLean.Impl.ISA.RV64.NumberRead

open BtcLean.Impl.ISA.Segwit (puts)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp data : Word}

set_option hygiene false in
/-- Start a block at the given offset of MakeScriptNum. The numbers are the start
and the length of the region that the block decodes. -/
macro "number_piece " start:num len:num : tactic => `(tactic| (
  refine region_enter (isa_region btcdRV64MakeScriptNum $start $len).property image
    run (by decide) rfl fun site eq mapped ex => ?_))

/-- MakeScriptNum opens its frame and compares the length with the limit. -/
theorem openNumber {n k : Nat} (image : Mapped btcdRV64MakeScriptNumBase btcdRV64MakeScriptNum m)
    (run : TextAccess p btcdRV64MakeScriptNumBase btcdRV64MakeScriptNum.size)
    (stack : r 2 = sp + 48) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 48).toNat)
    (write : Span p.writable sp 64) (align : sp.toNat % 8 = 0)
    (len : r 11 = word n) (few : n < 2 ^ 62) (limit : r 14 = word k) (most : k ≤ 5)
    (lax : r 13 &&& 255 = 0) :
    CheckedArrives p ⟨btcdRV64MakeScriptNumBase, r, m⟩ (fun t =>
      t.pc = (if k < n then btcdRV64MakeScriptNumBase + 222 else
        if n = 0 then btcdRV64MakeScriptNumBase + 208 else btcdRV64MakeScriptNumBase + 314) ∧
        t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
        (n ≤ k → n ≠ 0 → t.regs 5 = r 10 ∧ t.regs 6 = 0 ∧ t.regs 7 = 0 ∧ t.regs 10 = r 10 ∧
          t.regs 11 = word n) ∧
        t.mem = puts m sp [(0, 8, r 1), (0, 8, r 1), (56, 8, r 10)]) := by
  rw [show btcdRV64MakeScriptNumBase = btcdRV64MakeScriptNumBase + BitVec.ofNat 64 0 from rfl]
  number_piece 0 314
  rv_block mapped
  refine ⟨guard, ?_⟩
  rw [stack, ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  frame_run mapped ex read write align [stack]
  have wide : (word n).toInt = n ∧ (r 14).toInt = k := by
    rw [limit, word, word]
    constructor <;> rw [BitVec.toInt_eq_toNat_of_lt] <;> rw [BitVec.toNat_ofNat] <;> omega
  by_cases long : k < n
  · rw [len, ite_eq_left (by simp only [wide]; simpa using long)]
    subst eq
    exact ⟨_, .refl, by rw [ite_eq_left long]; rfl, BitVec.add_zero _, rfl,
      fun h => absurd long (by omega), by simp [puts]⟩
  rw [len, ite_eq_right (by simp only [wide]; simpa using long)]
  rv_block mapped
  rw [lax, ite_eq_left (by decide)]
  rv_block mapped
  subst eq
  by_cases zero : n = 0
  · subst zero
    rw [len, ite_eq_left (by decide)]
    exact ⟨_, .refl, by rw [ite_eq_right long]; rfl, BitVec.add_zero _, rfl,
      fun _ h => absurd rfl h, by simp [puts]⟩
  have some : n ≤ 5 := by omega
  rw [len, ite_eq_right (by interval_cases n <;> simp_all [word])]
  rv_block mapped
  exact ⟨_, .refl, by rw [ite_eq_right long, ite_eq_right zero]; rfl, BitVec.add_zero _, rfl,
    fun _ _ => ⟨rfl, rfl, rfl, rfl, len⟩, by simp [puts]⟩

/-- An item above the limit is an error with code 19. -/
theorem tooLong (image : Mapped btcdRV64MakeScriptNumBase btcdRV64MakeScriptNum m)
    (run : TextAccess p btcdRV64MakeScriptNumBase btcdRV64MakeScriptNum.size)
    (stack : r 2 = sp) (write : Span p.writable sp 64) (align : sp.toNat % 8 = 0) :
    ∃ text, CheckedArrives p ⟨btcdRV64MakeScriptNumBase + 222, r, m⟩ (fun t =>
      t.pc = btcdRV64ConvTTrampolineBase ∧ t.regs 1 = btcdRV64MakeScriptNumBase + 256 ∧
        t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = btcdRV64ScriptErrorTypeBase ∧
        t.regs 11 = sp + word 24 ∧
        t.mem = puts m sp [(24, 8, 19), (32, 8, text), (40, 8, 53)]) := by
  refine ⟨?_, ?_⟩
  rotate_left
  · number_piece 222 34
    rv_block mapped
    frame_run mapped ex read write align [stack]
    subst eq
    exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, by simp [put, word],
      by simp [puts, word]; rfl⟩

/-- The parser returns the error. -/
theorem leaveError {ra : Word} (image : Mapped btcdRV64MakeScriptNumBase btcdRV64MakeScriptNum m)
    (run : TextAccess p btcdRV64MakeScriptNumBase btcdRV64MakeScriptNum.size)
    (stack : r 2 = sp) (link : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (read : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64MakeScriptNumBase + 256, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 48 ∧ t.regs 27 = r 27 ∧ t.regs 11 = btcdRV64ErrorITabBase ∧
        t.mem = m) := by
  have ex : Need (some p) (fun p => TextAccess p btcdRV64MakeScriptNumBase
      btcdRV64MakeScriptNum.size) := Need.some.mpr run
  rv_block image
  rw [stack, link]
  exact ⟨read, even, rfl, trivial⟩

/-- One byte of the number. -/
theorem round {i n : Nat} {b acc : Word}
    (image : Mapped btcdRV64MakeScriptNumBase btcdRV64MakeScriptNum m)
    (run : TextAccess p btcdRV64MakeScriptNumBase btcdRV64MakeScriptNum.size) (few : n ≤ 5)
    (more : i < n) (len : r 11 = word n) (idx : r 7 = word i) (at_ : r 10 = data + word i)
    (sum : r 6 = acc) (allow : p.readable (data + word i)) (byte : readLE m (data + word i) 1 = b) :
    CheckedArrives p ⟨btcdRV64MakeScriptNumBase + 314, r, m⟩ (fun t =>
      t.pc = btcdRV64MakeScriptNumBase + 314 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 5 = r 5 ∧
        t.regs 11 = word n ∧ t.regs 7 = word (i + 1) ∧ t.regs 10 = data + word (i + 1) ∧
        t.regs 6 = acc ||| b <<< (8 * i) ∧ t.mem = m) := by
  have down : CheckedArrives p ⟨btcdRV64MakeScriptNumBase + 314, r, m⟩ (fun t =>
      t = ⟨btcdRV64MakeScriptNumBase + 276, r, m⟩) := by
    number_piece 314 4
    rv_block mapped
    rw [len, idx, ite_eq_left (by interval_cases n <;> interval_cases i <;> decide)]
    subst eq
    exact ⟨_, .refl, rfl⟩
  obtain ⟨_, path, rfl⟩ := down
  suffices h : CheckedArrives p ⟨btcdRV64MakeScriptNumBase + 276, r, m⟩ _ by
    obtain ⟨t, more, done⟩ := h
    exact ⟨t, path.trans more, done⟩
  number_piece 276 38
  rv_block mapped 38
  simp only [at_, idx, byte, sum]
  refine ⟨byte_access allow, _, .refl, ?_⟩
  subst eq
  refine ⟨rfl, rfl, rfl, rfl, len, by simp [word, put, BitVec.ofNat_add], ?_, ?_, rfl⟩
  · change data + word i + 1 = _
    rw [word, word, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  have small : i < 5 := by omega
  have ones (x : Word) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  simp only [put]
  interval_cases i <;> simp [word, ones]

/-- An empty item is zero. -/
theorem emptyNumber {ra : Word} (image : Mapped btcdRV64MakeScriptNumBase btcdRV64MakeScriptNum m)
    (run : TextAccess p btcdRV64MakeScriptNumBase btcdRV64MakeScriptNum.size)
    (stack : r 2 = sp) (link : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (read : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64MakeScriptNumBase + 208, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 48 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧ t.regs 11 = 0 ∧
        t.mem = m) := by
  have ex : Need (some p) (fun p => TextAccess p btcdRV64MakeScriptNumBase
      btcdRV64MakeScriptNum.size) := Need.some.mpr run
  rv_block image
  rw [stack, link]
  exact ⟨read, even, rfl, trivial⟩

/-- After the last byte the sign is applied. -/
theorem closeNumber {n : Nat} {last acc ra : Word}
    (image : Mapped btcdRV64MakeScriptNumBase btcdRV64MakeScriptNum m)
    (run : TextAccess p btcdRV64MakeScriptNumBase btcdRV64MakeScriptNum.size) (few : n < 5)
    (len : r 11 = word (n + 1)) (idx : r 7 = word (n + 1)) (at_ : r 5 = data) (sum : r 6 = acc)
    (allow : p.readable (data + word n)) (byte : readLE m (data + word n) 1 = last)
    (stack : r 2 = sp) (link : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (read : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64MakeScriptNumBase + 314, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 48 ∧ t.regs 27 = r 27 ∧
        t.regs 10 = (if last &&& 128 = 0 then acc else -(acc &&& ~~~((128 : Word) <<< (8 * n)))) ∧
        t.regs 11 = 0 ∧
        t.mem = m) := by
  have ex : Need (some p) (fun p => TextAccess p btcdRV64MakeScriptNumBase
      btcdRV64MakeScriptNum.size) := Need.some.mpr run
  have back : word (n + 1) + -1 = word n := by
    rw [word, word, BitVec.ofNat_add, BitVec.add_assoc]
    simp
  rv_block image
  rw [len, idx, ite_eq_right (by simp)]
  rv_block image
  simp only [len, at_, back, byte]
  refine ⟨byte_access allow, ?_⟩
  by_cases plain : last &&& 128 = 0
  · rw [ite_eq_left (by simpa using plain), ite_eq_left plain]
    rv_block image
    simp only [stack, link]
    exact ⟨read, even, trivial, trivial, sum, trivial⟩
  rw [ite_eq_right (by simpa using plain), ite_eq_right plain]
  rv_block image
  simp only [stack, link, sum]
  refine ⟨read, even, trivial, trivial, ?_, trivial⟩
  have mask : ((128#64 <<< (word n <<< 3 &&& 63).toNat &&&
      0 - if (word n <<< 3 &&& 255).toNat < (64#64).toNat then 1 else 0) ^^^ -1) =
      ~~~((128 : Word) <<< (8 * n)) := by interval_cases n <;> decide
  erw [mask]
  exact BitVec.zero_sub _

end BtcLean.Impl.ISA.RV64.NumberRead
