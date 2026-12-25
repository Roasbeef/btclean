import BtcLean.Impl.ISA.RV64.FrameRun
import BtcLean.Impl.ISA.RV64.LoopFrame
import BtcLean.Impl.ISA.RV64.TimeCode

/-!
  # Tactics for the code of the timelock opcodes on RV64

  The functions for OP_CHECKLOCKTIMEVERIFY and OP_CHECKSEQUENCEVERIFY share
  their first 182 bytes apart from the script flag. They also share the shape of
  each error. The tactics here run the common parts.

  Checked claims:
  * A small number is the same after the processor widens its low half.
  * The function computes the address of the top row of the stack.
  * A shifted index is the offset of an entry of a table.
-/

namespace BtcLean.Impl.ISA.RV64.Timelock

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Arithmetic
open BtcLean.Impl.ISA.Tokenizer (word)

/-- A small number stays the same when the processor widens its low half. -/
theorem widen {n : Nat} (small : n < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.truncate 32 (word n)) = word n ∧ (word n).toInt = n := by
  have whole : (word n).toNat = n := by rw [word, BitVec.toNat_ofNat]; omega
  have low : word n < 0x80000000#64 := by
    rw [BitVec.lt_def, whole]
    exact small
  refine ⟨?_, by rw [BitVec.toInt_eq_toNat_of_lt (by omega), whole]⟩
  generalize word n = w at low
  bv_decide

/-- The address that the function computes for a part of the top row. -/
theorem seat (main : Word) (n : Nat) (o : Word) :
    24 * word (n + 1) + (-24 + (main + o)) = StackPush.slot main n + o := by
  have step : (24 : Word) * word (n + 1) = word (24 * n) + 24 := by
    rw [word, word, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.mul_add]
    rfl
  rw [step, StackPush.slot, BitVec.add_assoc, ← BitVec.add_assoc 24,
    show (24 : Word) + -24 = 0#64 by decide, BitVec.zero_add, ← BitVec.add_assoc,
    BitVec.add_comm (word (24 * n)) main]

/-- The offset of an entry in a table of pointers. -/
theorem shift_eight (i : Nat) : word i <<< 3 = word (8 * i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [word, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- A number that fits 63 bits has the same signed value. -/
theorem toInt_word {n : Nat} (small : n < 2 ^ 63) : (word n).toInt = n := by
  have whole : (word n).toNat = n := by rw [word, BitVec.toNat_ofNat]; omega
  rw [BitVec.toInt_eq_toNat_of_lt (by omega), whole]

set_option hygiene false in
/-- Write the three words of a script error and call for its conversion. -/
macro (name := timeStores) "time_stores" : tactic => `(tactic| (
  simp only [stack]
  row_store write align
  simp only [stack, BitVec.add_assoc, BitVec.reduceAdd]
  row_store write align
  simp only [stack, BitVec.add_assoc, BitVec.reduceAdd]
  row_store write align
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, by simp [put, word, stack],
    by simp [Segwit.puts, word]; rfl⟩))

set_option hygiene false in
/-- Write an error of the function itself. The block has the given offset and
length. -/
macro "time_error " code:ident base:ident off:num len:num : tactic => `(tactic| (
  numeric_piece $code $base $off $len
  time_stores))

set_option hygiene false in
/-- Close the frame and return the type word in register 10. -/
macro (name := timeReturn) "time_return" : tactic => `(tactic| (
  rw [stack]
  have load := Spend.rvSlot (off := 0) (n := 8) read align (by decide) (by decide) (by decide)
  rw [show f + 0 = f from BitVec.add_zero _] at load
  subst eq
  first
  | exact ⟨load, even, rfl, trivial⟩
  | exact ⟨load, even, rfl, trivial, by decide, trivial⟩))

set_option hygiene false in
/-- Open the frame and test the script flag, 58 bytes of code. -/
macro "time_start " code:ident base:ident : tactic => `(tactic| (
  intro r m f vm image stack engine flags guard room read write align
  replace stack : r 2 = f + 72#64 := stack
  replace room : (readLE m (r 27 + 16) 8).toNat < (f + 72#64).toNat := room
  subst engine
  rw [show $base = $base + BitVec.ofNat 64 0 from rfl]
  numeric_piece $code $base 0 58
  refine ⟨guard, ?_⟩
  rw [stack, ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  frame_run mapped ex read write align [stack]
  refine ⟨flags, ?_⟩
  subst eq
  refine ⟨_, .refl, rfl, ?_, BitVec.add_zero _, rfl, rfl, by simp [Segwit.puts, word]⟩
  simp only [beq_iff_eq]
  rfl))

set_option hygiene false in
/-- Return nil without the flag. The last argument is the offset of the code. -/
macro "time_skip " code:ident base:ident off:num : tactic => `(tactic| (
  intro r m f link image stack quiet home even read
  subst home
  numeric_piece $code $base $off 78
  rw [quiet, ite_eq_left (by decide)]
  rv_block mapped
  rw [stack]
  exact ⟨read, even, rfl, trivial⟩))

set_option hygiene false in
/-- Keep the engine in the frame. -/
macro "time_keep " code:ident base:ident : tactic => `(tactic| (
  intro r m f image stack read write align
  numeric_piece $code $base 58 2
  subst eq
  rw [stack]
  exact ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), _, .refl, rfl, stack, rfl,
    rfl, rfl⟩))

set_option hygiene false in
/-- Write the error of an empty stack. -/
macro "time_empty " code:ident base:ident : tactic => `(tactic| (
  intro r m f image stack load none read write align
  refine ⟨28, ?_, 31, 146, .head _, ?_⟩
  rotate_left
  · numeric_piece $code $base 60 86
    refine ⟨load, ?_⟩
    rw [none, ite_eq_left (by decide)]
    rv_block mapped
    time_stores))

set_option hygiene false in
/-- Read the top row of the stack and call the number parser. -/
macro "time_peek " code:ident base:ident : tactic => `(tactic| (
  intro r m f vm main ptr len cap n image stack engine header lined array depth few lax row even
    slice own read align
  subst engine
  have at_ (o k : Nat) (fits : o + k ≤ 440) : Span p.readable (r 14 + BitVec.ofNat 64 o) k :=
    header.field o k fits
  numeric_piece $code $base 60 122
  have line (o : Nat) (fits : o < 440) (eight : o % 8 = 0) :
      (r 14 + BitVec.ofNat 64 o).toNat % 8 = 0 := by
    have := header.1
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine ⟨⟨line 296 (by decide) rfl, at_ 296 8 (by decide)⟩, ?_⟩
  obtain ⟨same, value⟩ := widen (n := n + 1) (by omega)
  rw [depth, same, value, ite_eq_right (by simp)]
  rv_block mapped
  have prior : word (n + 1) + -1 = word n := by
    rw [word, word, BitVec.ofNat_add]
    generalize BitVec.ofNat 64 n = w
    bv_decide
  rw [ite_eq_right (by
    rw [prior, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [decide_eq_true_eq]
    omega)]
  rv_block mapped
  refine ⟨⟨line 288 (by decide) rfl, at_ 288 8 (by decide)⟩, ?_⟩
  have first : 24 * word (n + 1) + (-24 + main) = StackPush.slot main n := by
    simpa only [BitVec.add_zero] using seat main n 0#64
  obtain ⟨one, two, three⟩ := slice
  have cell (o : Nat) (fits : o + 8 ≤ 24) (eight : o % 8 = 0) :
      DataAccess p.readable (StackPush.slot main n + BitVec.ofNat 64 o) 8 := by
    refine ⟨?_, row.field o 8 fits⟩
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have cell0 := cell 0 (by decide) rfl
  rw [show StackPush.slot main n + BitVec.ofNat 64 0 = _ from BitVec.add_zero _] at cell0
  rw [array, seat, seat, first]
  refine ⟨cell0, cell 8 (by decide) rfl, cell 16 (by decide) rfl, ?_⟩
  rv_block mapped
  rv_block mapped
  refine ⟨⟨Nat.mod_one _, at_ 312 1 (by decide)⟩, ?_⟩
  subst eq
  rw [show StackPush.slot main n + 0 = _ from BitVec.add_zero _] at one
  refine ⟨_, .refl, rfl, rfl, stack, rfl, one, two, ?_, rfl, rfl⟩
  · change readLE m (r 14 + 312) 1 &&& 255 = 0
    rw [lax]
    rfl))

set_option hygiene false in
/-- Return that error. The last argument is the length of the region. -/
macro "time_missing " code:ident base:ident len:num : tactic => `(tactic| (
  intro r m f link image stack home even read align
  subst home
  numeric_piece $code $base 146 $len
  rw [stack]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  subst eq
  rw [ite_eq_left (by decide)]
  rv_block mapped
  rw [stack]
  have load := Spend.rvSlot (off := 0) (n := 8) read align (by decide) (by decide) (by decide)
  rw [show f + 0 = f from BitVec.add_zero _] at load
  exact ⟨load, even, rfl, trivial⟩))

set_option hygiene false in
/-- Return the error of the parser. The last argument is the length of the region. -/
macro "time_bad " code:ident base:ident len:num : tactic => `(tactic| (
  intro r m f link image stack bad home even read
  subst home
  numeric_piece $code $base 182 $len
  rw [ite_eq_left (by simpa using bad)]
  rv_block mapped
  rw [stack]
  refine ⟨read, even, rfl, ?_⟩
  simpa using bad))

end BtcLean.Impl.ISA.RV64.Timelock
