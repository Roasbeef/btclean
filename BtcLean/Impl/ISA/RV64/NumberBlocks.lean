import BtcLean.Impl.ISA.HandlerImages
import BtcLean.Impl.ISA.RV64.NumberCode

/-!
  # Tactics for the code of the numeric opcodes on RV64

  The straight-line parts of the arithmetic and comparison opcodes differ only
  in their offsets and in the instructions that compute the result. The tactics
  here run the common parts.

  Checked claims:
  * Small numbers are equal exactly when their 64-bit words are, and their words
    have the same signed values.
-/

namespace BtcLean.Impl.ISA.RV64.Arithmetic

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Script.Interpreter (boolNumber)

/-- Small numbers keep their value as signed words. -/
theorem toInt_small {a : Int} (h : a.natAbs < 2 ^ 63) : (BitVec.ofInt 64 a).toInt = a := by
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega

/-- Different small numbers have different words. -/
theorem ofInt_small {a b : Int} (one : a.natAbs < 2 ^ 31) (two : b.natAbs < 2 ^ 31) :
    BitVec.ofInt 64 a = BitVec.ofInt 64 b ↔ a = b := by
  constructor
  · intro eq
    rw [← toInt_small (a := a) (by omega), eq, toInt_small (by omega)]
  · rintro rfl
    rfl

/-- Only the number zero has the word zero. -/
theorem zero_small {a : Int} (one : a.natAbs < 2 ^ 31) : BitVec.ofInt 64 a = 0 ↔ a = 0 :=
  ofInt_small one (b := 0) (by decide)

/-- btcd pushes one for a true condition. -/
theorem bool_true {q : Prop} [Decidable q] (yes : q) :
    (1 : Word) = BitVec.ofInt 64 (boolNumber q) := by
  rw [boolNumber, ite_eq_left yes]
  rfl

/-- It pushes zero for a false one. -/
theorem bool_false {q : Prop} [Decidable q] (no : ¬q) :
    (0 : Word) = BitVec.ofInt 64 (boolNumber q) := by
  rw [boolNumber, ite_eq_right no]
  rfl

set_option hygiene false in
/-- Run the block at an offset. The arguments are the code, its address, the
offset and the length of the decoded region. -/
macro "numeric_piece " code:ident base:ident off:num len:num : tactic => `(tactic| (
  change CheckedArrives p ⟨$base + BitVec.ofNat 64 $off, r, m⟩ _
  refine region_enter (isa_region $code $off $len).property image run (by decide) rfl
    fun site eq mapped ex => ?_
  rv_block mapped))

set_option hygiene false in
/-- The prologue and the call for the first number. The last two arguments are
the length of the block and the size of the frame. -/
macro "number_start " code:ident base:ident len:num size:num : tactic => `(tactic| (
  intro r m f vm image stack engine nil guard room read write align
  replace stack : r 2 = f + BitVec.ofNat 64 $size := stack
  replace room : (readLE m (r 27 + 16) 8).toNat < (f + BitVec.ofNat 64 $size).toNat := room
  subst engine
  rw [show $base = $base + BitVec.ofNat 64 0 from rfl]
  numeric_piece $code $base 0 $len
  refine ⟨guard, ?_⟩
  rw [stack, ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  frame_run mapped ex read write align [stack]
  refine ⟨nil, ?_⟩
  frame_run mapped ex read write align [stack]
  subst eq
  exact ⟨_, .refl, rfl, rfl, BitVec.add_zero _, rfl, rfl, by simp [Segwit.puts, Tokenizer.word]⟩))

set_option hygiene false in
/-- Keep a number and call for the next one. The last argument is the offset of
the slot with the stack. -/
macro "number_more " code:ident base:ident off:num len:num self:num : tactic => `(tactic| (
  replace own : readLE m (f + BitVec.ofNat 64 $self) 8 = self := own
  subst own
  numeric_piece $code $base $off $len
  rw [fine, ite_eq_right (by decide)]
  rv_block mapped
  frame_run mapped ex read write align [stack]
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl,
    by simp [Segwit.puts, numberSlot, Tokenizer.word]⟩))

set_option hygiene false in
/-- Return the error of a pop. -/
macro "number_fail " code:ident base:ident off:num len:num : tactic => `(tactic| (
  subst home
  numeric_piece $code $base $off $len
  first
  | rw [ite_eq_left (by simpa using bad)]
  | rw [ite_eq_right (by simpa using bad)]
  rv_block mapped
  rw [stack]
  exact ⟨read, even, rfl, trivial⟩))

set_option hygiene false in
/-- Return nil. -/
macro "number_done " code:ident base:ident off:num len:num : tactic => `(tactic| (
  subst home
  numeric_piece $code $base $off $len
  first
  | rw [stack]
  | (rv_block mapped
     rw [stack])
  exact ⟨read, even, rfl, trivial⟩))

set_option hygiene false in
/-- Start the block that computes the result. The last argument is the offset
of the slot with the stack. -/
macro "number_push " code:ident base:ident off:num len:num self:num : tactic => `(tactic| (
  replace own : readLE m (f + BitVec.ofNat 64 $self) 8 = self := own
  subst own
  numeric_piece $code $base $off $len
  first
  | rw [fine, ite_eq_left (by decide)]
  | rw [fine, ite_eq_right (by decide)]
  rv_block mapped))

set_option hygiene false in
/-- End that block. The push returns to the given offset. -/
macro "number_answer " back:num result:term:max : tactic => `(tactic| (
  frame_run mapped ex read read align [stack]
  subst eq
  exact ⟨_, .refl, rfl, ⟨$back, by decide, rfl⟩, stack, rfl, rfl, $result, rfl⟩))

/-- The values of the opcodes fit a word. -/
macro (name := numberSmall) "number_small" : tactic => `(tactic| (
  try dsimp only
  first
  | omega
  | (rw [Int.abs_eq_natAbs]
     omega)
  | (unfold BtcLean.Script.Interpreter.boolNumber
     split <;> decide)))

end BtcLean.Impl.ISA.RV64.Arithmetic
