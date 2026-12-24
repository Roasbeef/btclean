import BtcLean.Impl.ISA.LegacySerializerImages
import BtcLean.Impl.ISA.Spend.NextCursor
import BtcLean.Impl.ISA.X86.DeletionEntry

/-!
  # The loop blocks of FindAndDelete on x86-64

  The loop copies the bytes up to the current opcode. Then it compares the
  script with the pattern at this opcode, and it repeats this test after each
  removed occurrence. If there is no occurrence, scriptOpEnd gives the next
  opcode.

  Checked claims:
  * Each block saves and reloads the buffer and the offsets at the same places.
  * The flag records whether the loop removed an occurrence.
-/

namespace BtcLean.Impl.ISA.X86.Deletion

open BtcLean.Impl.Btcd.RiscV (Word Memory readByte readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (word_value sliceOffset)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

/-- The saved output slice. -/
abbrev outs (buf : Word) (size k : Nat) : Fields :=
  [(96, 8, buf), (56, 8, word size), (48, 8, word k)]

/-- The saved output slice, offset and flag during the copy. -/
abbrev copying (buf : Word) (size k pos : Nat) (changed : Bool) : Fields :=
  (72, 8, word pos) :: (47, 1, mark changed) :: outs buf size k

/-- The saved output slice, offset, flag and remaining length during the
test. -/
abbrev testing (buf : Word) (size k pos : Nat) (changed : Bool) : Fields :=
  (64, 8, word pos) :: (47, 1, mark changed) :: (88, 8, word (size - pos)) :: outs buf size k

/-- The registers at the test. -/
def Tests (size n pos : Nat) (changed : Bool) (r : Nat → Word) : Prop :=
  r 2 = word n ∧ r 6 = word size ∧ r 7 = word pos ∧ r 8 = mark changed

/-- The registers after the comparison. -/
def Compared (size n pos : Nat) (changed : Bool) (r : Nat → Word) : Prop :=
  r 2 = word n ∧ r 3 = word size ∧ r 7 = word pos ∧ r 8 = mark changed

variable {p : Permissions} {H : GoHeap} {sp g link src pat buf : Word}
  {depth size cap n k cut pos next cost : Nat} {changed : Bool} {I : Word → Prop}
  {start first : Memory} {s : State}

/-- Two sizes add up. -/
theorem total (a b : Nat) : word a + word b = word (a + b) := by
  rw [word, word, word, ← BitVec.ofNat_add]

/-- The offset of a slice, computed without a branch. -/
theorem masked (order : pos ≤ cap) (fit : cap < 2 ^ 63) :
    (word pos - word cap).sshiftRight 63 &&& word pos = word (if pos < cap then pos else 0) :=
  (BitVec.and_comm _ _).trans (sliceOffset order fit)

/-- The loop saves its state and copies the pending bytes. -/
theorem copy (h : Kept p H layout sp g depth I start first (args link src size cap pat n) cost
      s.mem)
    (code : Linked p I start (here, btcdAMD64FindAndDelete)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 153) sp g s)
    (regs : Loads buf size k cut pos changed s.regs)
    (order : cut ≤ pos ∧ pos ≤ size ∧ size ≤ cap ∧ cap < 2 ^ 63) (fits : k + (pos - cut) ≤ size) :
    CheckedArrives p s fun u => ∃ q, Kept p H layout sp g depth I start first
        (copying buf size (k + (pos - cut)) pos changed ++ args link src size cap pat n) cost q ∧
      Enters btcdAMD64MemmoveBase (here + 315) sp g q u ∧ u.regs 0 = buf + word k ∧
      u.regs 3 = src + word (if cut < cap then cut else 0) ∧ u.regs 1 = word (pos - cut) := by
  obtain ⟨r0, r3, r6, r2, r1, r7⟩ := regs
  have ex := code.1
  have text := code.now h.frame
  have capAt : readLE s.mem (sp + 144) 8 = word cap := h.holds (144, 8, _) (by field_mem)
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [capAt, r1]
  rw [word_value (by omega), word_value (by omega), ite_eq_right (by simp; omega)]
  refine ⟨h.get user 144 8 (by decide), ?_⟩
  go_step text run [r1, r2]
  rw [ite_eq_right (not_above_words (by omega) (by omega))]
  go_flag user code h text run 47 changed r7
  go_store user code h text run 72 8 (word pos) r1
  have srcAt : readLE _ (sp + 128) 8 = src := h.holds (128, 8, _) (by field_mem)
  have sum : word (pos - cut) + word k = word (k + (pos - cut)) := by rw [total, Nat.add_comm]
  go_step text run [r1, r2, r3, r6, word_sub order.1, sum,
    masked (show cut ≤ cap by omega) order.2.2.2, srcAt]
  rw [word_value (by omega), word_value (by omega), ite_eq_left (by simpa using fits)]
  refine ⟨h.get user 128 8 (by decide), ?_⟩
  go_store user code h text run 56 8 (word size) r3
  go_store user code h text run 96 8 buf r0
  go_store user code h text run 48 8 (word (k + (pos - cut))) rfl
  go_forget h (copying buf size (k + (pos - cut)) pos changed ++ args link src size cap pat n)
  go_step text run [r0, r6]
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl,
    BitVec.add_comm _ _, rfl⟩

/-- The loop reloads its state after the copy. -/
theorem copied (h : Kept p H layout sp g depth I start first
      (copying buf size k pos changed ++ args link src size cap pat n) cost s.mem)
    (code : Linked p I start (here, btcdAMD64FindAndDelete)) (user : Canonical p)
    (run : Runs (here + 315) sp g s) :
    CheckedArrives p s fun u => Runs (here + 356) sp g u ∧ Tests size n pos changed u.regs ∧
      u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  have sizeAt : readLE s.mem (sp + 136) 8 = word size := h.holds (136, 8, _) (by field_mem)
  have countAt : readLE s.mem (sp + 160) 8 = word n := h.holds (160, 8, _) (by field_mem)
  have posAt : readLE s.mem (sp + 72) 8 = word pos := h.holds (72, 8, _) (by field_mem)
  have flagAt : readLE s.mem (sp + 47) 1 = mark changed := h.holds (47, 1, _) (by field_mem)
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 356 run [sizeAt, countAt, posAt, flagAt]
  exact ⟨h.get user 160 8 (by decide), h.get user 136 8 (by decide), h.get user 72 8 (by decide),
    h.get user 47 1 (by decide), by dsimp only; decide, _, .refl,
    ⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩

/-- The test asks for a comparison, or the rest is too short for the
pattern. -/
theorem test (h : Kept p H layout sp g depth I start first
      (outs buf size k ++ args link src size cap pat n) cost s.mem)
    (code : Linked p I start (here, btcdAMD64FindAndDelete)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 356) sp g s) (regs : Tests size n pos changed s.regs)
    (order : pos ≤ size ∧ size ≤ cap ∧ cap < 2 ^ 63) (small : n < 2 ^ 63) :
    CheckedArrives p s fun u => ∃ q, Kept p H layout sp g depth I start first
        (testing buf size k pos changed ++ args link src size cap pat n) cost q ∧
      if n ≤ size - pos then
        Enters btcdAMD64MemEqualBase (here + 466) sp g q u ∧
          u.regs 0 = src + word (if pos < cap then pos else 0) ∧ u.regs 3 = pat ∧
          u.regs 1 = word n
      else Runs (here + 498) sp g u ∧ u.mem = q ∧ Compared size n pos changed u.regs ∧
        (u.regs 0).truncate 8 = 0 := by
  obtain ⟨r2, r6, r7, r8⟩ := regs
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_store user code h text run 64 8 (word pos) r7
  go_flag user code h text run 47 changed r8
  go_store user code h text run 88 8 (word (size - pos))
    (by rw [r6, r7]; exact word_sub order.1)
  go_forget h (testing buf size k pos changed ++ args link src size cap pat n)
  go_step text run [r2, r6, r7, word_sub order.1]
  rw [word_signed small, word_signed (by omega)]
  by_cases room : n ≤ size - pos
  · rw [ite_eq_left (by simpa using room)]
    have srcAt : readLE _ (sp + 128) 8 = src := h.holds (128, 8, _) (by field_mem)
    have capAt : readLE _ (sp + 144) 8 = word cap := h.holds (144, 8, _) (by field_mem)
    have patAt : readLE _ (sp + 152) 8 = pat := h.holds (152, 8, _) (by field_mem)
    go_step text run [r2, r7, capAt, total n pos]
    rw [word_value (by omega), word_value (by omega), ite_eq_right (by simp; omega)]
    refine ⟨h.get user 144 8 (by decide), ?_⟩
    go_step text run [r7]
    rw [ite_eq_right (not_above_words (by omega) (by omega))]
    go_step text run [r2, r7, srcAt, patAt, masked (show pos ≤ cap by omega) order.2.2]
    refine ⟨h.get user 128 8 (by decide), h.get user 152 8 (by decide), h.below user deep,
      by dsimp only; decide, _, .refl, _, h, ?_⟩
    rw [ite_eq_left room]
    exact ⟨⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl⟩
  rw [ite_eq_right (by simpa using room)]
  go_step text 498 run []
  refine ⟨by dsimp only; decide, _, .refl, _, h, ?_⟩
  rw [ite_eq_right room]
  exact ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, rfl,
    ⟨r2, rfl, r7, r8⟩, by simp [put_apply]⟩

/-- The loop reloads its state after the comparison. -/
theorem compared (h : Kept p H layout sp g depth I start first
      (testing buf size k pos changed ++ args link src size cap pat n) cost s.mem)
    (code : Linked p I start (here, btcdAMD64FindAndDelete)) (user : Canonical p)
    (run : Runs (here + 466) sp g s) :
    CheckedArrives p s fun u => Runs (here + 498) sp g u ∧ Compared size n pos changed u.regs ∧
      u.regs 0 = s.regs 0 ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  have sizeAt : readLE s.mem (sp + 136) 8 = word size := h.holds (136, 8, _) (by field_mem)
  have countAt : readLE s.mem (sp + 160) 8 = word n := h.holds (160, 8, _) (by field_mem)
  have posAt : readLE s.mem (sp + 64) 8 = word pos := h.holds (64, 8, _) (by field_mem)
  have flagAt : readLE s.mem (sp + 47) 1 = mark changed := h.holds (47, 1, _) (by field_mem)
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 498 run [sizeAt, countAt, posAt, flagAt]
  exact ⟨h.get user 160 8 (by decide), h.get user 136 8 (by decide), h.get user 88 8 (by decide),
    h.get user 64 8 (by decide), h.get user 47 1 (by decide), by dsimp only; decide, _, .refl,
    ⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl,
    rfl⟩

/-- An occurrence is skipped, and the test runs again. -/
theorem hit (h : Kept p H layout sp g depth I start first
      (testing buf size k pos changed ++ args link src size cap pat n) cost s.mem)
    (code : Linked p I start (here, btcdAMD64FindAndDelete))
    (run : Runs (here + 498) sp g s) (regs : Compared size n pos changed s.regs)
    (yes : (s.regs 0).truncate 8 = 1) :
    CheckedArrives p s fun u => Runs (here + 356) sp g u ∧ Tests size n (pos + n) true u.regs ∧
      u.mem = s.mem := by
  obtain ⟨r2, r3, r7, r8⟩ := regs
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run []
  rw [yes, ite_eq_left (by decide)]
  go_step text 356 run [r7, r2, r3, total]
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, ⟨r2, rfl, rfl, rfl⟩, rfl⟩

/-- Without an occurrence the loop asks for the next opcode. -/
theorem miss (h : Kept p H layout sp g depth I start first
      (testing buf size k pos changed ++ args link src size cap pat n) cost s.mem)
    (code : Linked p I start (here, btcdAMD64FindAndDelete)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 498) sp g s)
    (regs : Compared size n pos changed s.regs) (no : (s.regs 0).truncate 8 = 0) :
    CheckedArrives p s fun u => Enters btcdAMD64ScriptOpEndBase (here + 527) sp g s.mem u ∧
      u.regs 0 = src ∧ u.regs 3 = word size ∧ u.regs 7 = word pos := by
  obtain ⟨r2, r3, r7, r8⟩ := regs
  have ex := code.1
  have text := code.now h.frame
  have srcAt : readLE s.mem (sp + 128) 8 = src := h.holds (128, 8, _) (by field_mem)
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run []
  rw [no, ite_eq_right (by decide)]
  go_step text run [srcAt]
  exact ⟨h.get user 128 8 (by decide), h.get user 144 8 (by decide), h.below user deep,
    by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, r3, r7⟩

/-- The next opcode becomes the current one. -/
theorem advance (h : Kept p H layout sp g depth I start first
      (testing buf size k pos changed ++ args link src size cap pat n) cost s.mem)
    (code : Linked p I start (here, btcdAMD64FindAndDelete)) (user : Canonical p)
    (run : Runs (here + 527) sp g s) (value : s.regs 0 = word next) (small : next < 2 ^ 63) :
    CheckedArrives p s fun u => Runs (here + 153) sp g u ∧
      Loads buf size k pos next changed u.regs ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  have bufAt : readLE s.mem (sp + 96) 8 = buf := h.holds (96, 8, _) (by field_mem)
  have roomAt : readLE s.mem (sp + 56) 8 = word size := h.holds (56, 8, _) (by field_mem)
  have lenAt : readLE s.mem (sp + 48) 8 = word k := h.holds (48, 8, _) (by field_mem)
  have posAt : readLE s.mem (sp + 64) 8 = word pos := h.holds (64, 8, _) (by field_mem)
  have flagAt : readLE s.mem (sp + 47) 1 = mark changed := h.holds (47, 1, _) (by field_mem)
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [value]
  rw [word_signed small, ite_eq_left (by simp)]
  go_step text 153 run [bufAt, roomAt, lenAt, posAt, flagAt]
  exact ⟨h.get user 64 8 (by decide), h.get user 56 8 (by decide), h.get user 48 8 (by decide),
    h.get user 96 8 (by decide), h.get user 47 1 (by decide), by dsimp only; decide, _, .refl,
    ⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩,
    ⟨rfl, rfl, rfl, rfl, value, rfl⟩, rfl⟩

end BtcLean.Impl.ISA.X86.Deletion
