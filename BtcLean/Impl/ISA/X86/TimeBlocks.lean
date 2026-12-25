import BtcLean.Impl.ISA.Timelock
import BtcLean.Impl.ISA.X86.PopRun
import BtcLean.Impl.ISA.X86.TimeCode

/-!
  # Tactics for the code of the timelock opcodes on x86-64

  The functions for OP_CHECKLOCKTIMEVERIFY and OP_CHECKSEQUENCEVERIFY share
  their first 197 bytes apart from the script flag. They also share the shape of
  each error. The tactics here run the common parts.

  Checked claims:
  * A number of four bytes is its own low half.
  * The branch on one bit of a word is the branch on the masked word.
  * The mask of a relative lock time gives the same number in the low half of a
    register.
-/

namespace BtcLean.Impl.ISA.X86.Timelock

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- A number of four bytes is its own low half. -/
theorem read_half {m : Memory} {a : Word} :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (readLE m a 4)) = readLE m a 4 := by
  rw [Handler.read_low]
  simp

/-- The test of one bit is the test of the masked word. -/
theorem bit_clear (v : Word) (i : Nat) (small : i < 64) :
    (!v.getLsbD i) = true ↔ v &&& (1#64 <<< i) = 0 := by
  constructor
  · intro no
    apply BitVec.eq_of_getLsbD_eq
    intro j lt
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one,
      Bool.not_eq_true'] at no ⊢
    by_cases eq : j = i
    · subst eq
      simp [no]
    · simp only [Nat.ofNat_pos, decide_true, Bool.true_and, BitVec.ofNat_eq_ofNat,
        BitVec.getLsbD_zero, Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq,
        Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, not_lt, and_imp]
      omega
  · intro none
    have := congrArg (BitVec.getLsbD · i) none
    simpa [small] using this

/-- A bit of a number is a bit of its word. -/
theorem word_bit (k i : Nat) (small : i < 64) : (word k).getLsbD i = k.testBit i := by
  rw [word, BitVec.getLsbD_ofNat]
  simp [small]

/-- The low half of the masked word is the masked number. -/
theorem masked {k : Nat} (small : k < 2 ^ 64) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (word k &&& 0x40ffff))).toInt =
      (k &&& 0x40ffff : Nat) := by
  have low : k &&& 0x40ffff ≤ 0x40ffff := Nat.and_le_right
  have half : BitVec.zeroExtend 64 (BitVec.truncate 32 (word k &&& 0x40ffff)) =
      word k &&& 0x40ffff := by
    generalize word k = w
    bv_decide
  have whole : word k &&& 0x40ffff = word (k &&& 0x40ffff) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (by omega)]
    rfl
  rw [half, whole, word, ← BitVec.ofInt_natCast,
    BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]

set_option hygiene false in
/-- Start a block. -/
macro (name := timeBlock) "x86_time_block" : tactic => `(tactic| (
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_))

set_option hygiene false in
/-- Return from the function. The link is at offset 72. -/
macro (name := timeReturn) "x86_time_return" : tactic => `(tactic| (
  go_step text run [ret]
  first
  | exact ⟨h.get user 64 8 (by decide), h.get user 72 8 (by decide), canonical,
      ⟨rfl, rfl, run.thread, run.low, run.high⟩, rfl⟩
  | exact ⟨h.get user 64 8 (by decide), h.get user 72 8 (by decide), canonical,
      rfl, rfl, run.thread, run.low, run.high⟩
  | exact ⟨h.get user 64 8 (by decide), h.get user 72 8 (by decide), canonical,
      ⟨rfl, rfl, run.thread, run.low, run.high⟩, rfl, by assumption⟩
  | exact ⟨h.get user 64 8 (by decide), h.get user 72 8 (by decide), canonical,
      ⟨rfl, rfl, run.thread, run.low, run.high⟩, by assumption⟩
  | exact ⟨h.get user 64 8 (by decide), h.get user 72 8 (by decide), canonical,
      ⟨rfl, rfl, run.thread, run.low, run.high⟩, by decide⟩))

set_option hygiene false in
/-- Write an error to the frame and call for its conversion. The arguments are
the error code, the length of the message and the offset of the return. -/
macro (name := timeError) "x86_time_error " code:num len:num exit:num : tactic => `(tactic| (
  go_step text run []
  go_put user code h text 40 8 $code rfl
  go_step text run []
  go_put user code h text 48 8 _ rfl
  go_step text run []
  go_put user code h text 56 8 $len rfl
  go_step text run []
  go_forget h [(56, 8, _), (48, 8, _), (40, 8, _), (72, 8, link)]
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, $exit, by decide, _, _, _, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    show _ + _ = btcdAMD64ScriptErrorTypeBase by decide, rfl⟩))

set_option hygiene false in
/-- Open the frame and test the bit of the script flag. -/
macro (name := timeOpens) "x86_time_opens " bit:num : tactic => `(tactic| (
  intro sp g link vm flags depth first s h run engine read fixed eq
  x86_time_block
  go_open user code h text run 72 64 [(72, 8, link)]
  rw [engine, read_half, (h.frame.read fixed).trans eq]
  refine ⟨read, by dsimp only; split <;> decide, _, .refl, h,
    ⟨?_, rfl, run.thread, run.low, run.high⟩, engine, rfl⟩
  simp only [bit_clear _ $bit (by decide)]
  rfl))

set_option hygiene false in
/-- Return nil without the flag. -/
macro (name := timeSkip) "x86_time_skip" : tactic => `(tactic| (
  intro sp g link depth cost first s l h home canonical run quiet
  have ret : readLE s.mem (sp + 72#64) 8 = link := h.holds (72, 8, link) home
  x86_time_block
  go_step text run []
  rw [ite_eq_left ((bit_clear _ 2 (by decide)).mpr quiet)]
  x86_time_return))

set_option hygiene false in
/-- Keep the engine in the frame. -/
macro (name := timeKeep) "x86_time_keep" : tactic => `(tactic| (
  intro sp g link vm depth cost first s h run engine
  x86_time_block
  go_step text 35 run [engine]
  go_put user code h text 112 8 vm rfl
  exact ⟨by dsimp only; decide, _, .refl, h,
    ⟨rfl, run.stack, run.thread, run.low, run.high⟩, engine⟩))

set_option hygiene false in
/-- The error of an empty stack. -/
macro (name := timeEmpty) "x86_time_empty" : tactic => `(tactic| (
  intro sp g link vm depth cost first s h deep run engine read count
  x86_time_block
  go_step text run [engine, count]
  refine ⟨read, ?_⟩
  rw [ite_eq_left (by decide)]
  x86_time_error 28 31 138))

set_option hygiene false in
/-- Load the top item and call the number parser. -/
macro (name := timePeek) "x86_time_peek" : tactic => `(tactic| (
  intro sp g link vm main ptr len cap n depth cost first s h deep run engine read table count few
    row item lax
  have deep' : UserSpan p.readable (vm + 296) 8 := by
    simpa [BitVec.add_assoc, word] using read.field 8 8 (by decide)
  have table' : UserSpan p.readable (vm + 288) 8 := by simpa using read.field 0 8 (by decide)
  have lax' : UserSpan p.readable (vm + 312) 1 := by
    simpa [BitVec.add_assoc, word] using read.field 24 1 (by decide)
  have part (off : Nat) (fits : off + 8 ≤ 24) := row.field off 8 fits
  x86_time_block
  go_step text run [engine, count]
  refine ⟨deep', ?_⟩
  rw [ite_eq_right (by
    rw [word, BitVec.truncate, BitVec.setWidth_ofNat_of_le (by decide), ← BitVec.ofInt_natCast,
      BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
    simp)]
  have prev : word (n + 1) + -1 = word n := word_pred (Nat.succ_pos n)
  go_step text run [prev]
  rw [ite_eq_right (above_words (Nat.lt_succ_self n) (by omega))]
  have seat (o : Word) : main + (word (24 * n) + o) = main + word (24 * n) + o :=
    (BitVec.add_assoc _ _ _).symm
  have first' : readLE s.mem (main + word (24 * n)) 8 = ptr := by
    have := item.1
    rwa [show main + word (24 * n) + 0 = _ from BitVec.add_zero _] at this
  go_step text run [engine, table, Pop.top_slot n, seat]
  rw [first', show readLE s.mem (main + word (24 * n) + 8) 8 = len from item.2.1]
  refine ⟨table', by simpa using part 0 (by decide), part 8 (by decide), part 16 (by decide), ?_⟩
  go_step text run []
  go_step text run [engine, lax]
  exact ⟨lax', h.below user deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl, rfl⟩))

set_option hygiene false in
/-- Return the error of the parser. -/
macro (name := timeBad) "x86_time_bad" : tactic => `(tactic| (
  intro sp g link depth cost first s l h home canonical run bad
  have ret : readLE s.mem (sp + 72#64) 8 = link := h.holds (72, 8, link) home
  x86_time_block
  go_step text run []
  rw [ite_eq_left (by simpa using bad)]
  x86_time_return))

set_option hygiene false in
/-- The error of a negative number, from the test of the parser's error. The
arguments are the length of the message and the offset of the return. -/
macro (name := timeNegative) "x86_time_negative " len:num exit:num : tactic => `(tactic| (
  intro sp g link vm depth cost first s n h deep run fine value small low
  x86_time_block
  go_step text run [fine]
  rw [ite_eq_right (by decide)]
  go_step text run [value]
  rw [ite_eq_left (by
    rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
    simpa using low)]
  x86_time_error 56 $len $exit))

set_option hygiene false in
/-- Return the error that comes back to an offset. Some of these blocks load the
engine again. -/
macro (name := timeBack) "x86_time_back" : tactic => `(tactic| (
  have ret : readLE s.mem (sp + 72#64) 8 = link := h.holds (72, 8, link) home
  x86_time_block
  go_step text run [ret]
  try refine ⟨h.get user 112 8 (by decide), ?_⟩
  try go_step text run [ret]
  try go_step text run [ret]
  exact ⟨h.get user 64 8 (by decide), h.get user 72 8 (by decide), canonical,
    rfl, rfl, run.thread, run.low, run.high⟩))

end BtcLean.Impl.ISA.X86.Timelock
