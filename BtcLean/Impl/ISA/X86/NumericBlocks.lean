import BtcLean.Impl.ISA.X86.GoPrologue
import BtcLean.Impl.ISA.X86.NumericCode
import BtcLean.Impl.ISA.X86.StackNeeds

/-!
  # Tactics for the numeric opcodes on x86-64

  The Go compiler gives all numeric opcodes nearly the same code. The tactics
  here follow its parts. They get the numbers of the listing: `F` and `B` are
  the offsets of the return address and of the saved frame pointer, and `S` is
  the slot of the address of the stack.

  Checked claims:
  * A test of the error of a pop has two outcomes.
  * Small numbers compare as 64-bit words.
-/

namespace BtcLean.Impl.ISA.X86.Numeric

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Script.Interpreter (boolNumber)

/-- The test of an error that is not nil. -/
theorem bad_test {x : Word} (h : x ≠ 0) : (x == 0) = false := by simpa using h

/-- A small number in a register. -/
theorem toInt_small {v : Int} (h : v.natAbs < 2 ^ 63) : (BitVec.ofInt 64 v).toInt = v := by
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le] <;> omega

/-- Two small numbers in registers are equal when the numbers are. -/
theorem same_small {v w : Int} (one : v.natAbs < 2 ^ 63) (two : w.natAbs < 2 ^ 63) :
    BitVec.ofInt 64 v = BitVec.ofInt 64 w ↔ v = w :=
  ⟨fun h => by rw [← toInt_small one, h, toInt_small two], fun h => by rw [h]⟩

/-- A comparison that holds pushes one. -/
theorem bool_true {q : Prop} [Decidable q] (h : q) :
    (1 : Word) = BitVec.ofInt 64 (boolNumber q) := by
  rw [boolNumber, ite_eq_left h]
  rfl

/-- A comparison that fails pushes zero. -/
theorem bool_false {q : Prop} [Decidable q] (h : ¬q) :
    (0 : Word) = BitVec.ofInt 64 (boolNumber q) := by
  rw [boolNumber, ite_eq_right h]
  rfl

/-- `numeric_text code h text run` starts a block at the state of `run`. -/
macro (name := numericText) "numeric_text " code:ident h:ident text:ident run:ident : tactic =>
  `(tactic| (
    have ex := And.left $code
    have $text := Linked.now $code (Kept.frame $h)
    dsimp only at $text:ident ex
    refine from_pc (Runs.pc $run) ?_))

/-- `numeric_opens user code F B S` proves that an opcode function opens its
frame and asks for the first number. -/
macro (name := numericOpens) "numeric_opens " user:ident code:ident F:num B:num S:num : tactic =>
  `(tactic| (
    intro sp g link vm depth first s h deep run engine nil
    numeric_text $code h text run
    go_open $user $code h text run $F $B [($F, 8, link)]
    rw [engine]
    refine ⟨nil, ?_⟩
    go_put $user $code h text $S 8 (vm + 288) rfl
    go_step text run []
    exact ⟨h.below $user deep, by dsimp only; decide, _, .refl, _, h,
      ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl⟩))

/-- `numeric_leaves user text h run home canonical F B` follows the end of an
opcode function. -/
macro (name := numericLeaves) "numeric_leaves " user:ident text:ident h:ident run:ident home:ident
    canonical:ident F:num B:num : tactic =>
  `(tactic| (
    have ret : readLE _ (_ + BitVec.ofNat 64 $F) 8 = _ := Kept.holds $h _ $home
    go_step $text:ident $run:ident [ret]
    exact ⟨($h).get $user $B 8 (by decide), ($h).get $user $F 8 (by decide), $canonical,
      ⟨rfl, rfl, ($run).thread, ($run).low, ($run).high⟩⟩))

/-- `numeric_fails user code F B` proves that an opcode with at most three
numbers returns the error of a pop. -/
macro (name := numericFails) "numeric_fails " user:ident code:ident F:num B:num : tactic =>
  `(tactic| (
    intro sp g link depth cost k first s l lt h home canonical run bad
    interval_cases k <;> (
      numeric_text $code h text run
      go_step text run []
      simp only [bad_test bad, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      numeric_leaves $user text h run home canonical $F $B)))

/-- `numeric_done user code F B` proves that an opcode returns nil after its
push, for each of its return points. -/
macro (name := numericDone) "numeric_done " user:ident code:ident F:num B:num : tactic =>
  `(tactic| (
    intro sp g link depth cost e first s l mem h home canonical run
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    first
      | subst mem
      | rcases mem with mem | mem <;> subst mem
    all_goals
      numeric_text $code h text run
      first
        | numeric_leaves $user text h run home canonical $F $B
        | go_step text run []
          numeric_leaves $user text h run home canonical $F $B))

/-- `numeric_keeps user code h text run fine top N S v` stores the number `v` in
the slot `N` and calls PopInt again. The address of the stack is in the slot
`S`. -/
macro (name := numericKeeps) "numeric_keeps " user:ident code:ident h:ident deep:ident run:ident
    fine:ident top:ident N:num S:num v:term:max stk:term:max : tactic =>
  `(tactic| (
    numeric_text $code $h text $run
    go_step text $run:ident [$fine:term]
    simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    go_step text $run:ident [$top:term]
    go_put $user $code $h text $N 8 (BitVec.ofInt 64 $v) rfl
    have self := known% $h $S 8 $stk
    go_step text $run:ident [self]
    exact ⟨($h).get $user $S 8 (by decide), ($h).below $user $deep, by dsimp only; decide, _,
      .refl, _, $h, ⟨⟨by dsimp only; decide, rfl, ($run).thread, ($run).low, ($run).high⟩,
        rfl⟩, rfl⟩))

/-- `numeric_last code h text run fine top self S stk` follows an opcode from
the return of its last pop to its first branch or load. The address of the
stack is in the slot `S`. -/
macro (name := numericLast) "numeric_last " code:ident h:ident text:ident run:ident fine:ident
    top:ident self:ident S:num stk:term:max : tactic =>
  `(tactic| (
    numeric_text $code $h $text $run
    go_step $text:ident $run:ident [$fine:term]
    simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have $self := known% $h $S 8 $stk
    go_step $text:ident $run:ident [$top:term, $self:term]))

/-- `numeric_two user code h text run fine top self one stk b` does the same for
an opcode with two numbers. It loads the first one, `b`. -/
macro (name := numericTwo) "numeric_two " user:ident code:ident h:ident text:ident run:ident
    fine:ident top:ident self:ident one:ident stk:term:max b:term:max : tactic =>
  `(tactic| (
    numeric_text $code $h $text $run
    go_step $text:ident $run:ident [$fine:term]
    simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have $self := known% $h 24 8 $stk
    have $one := known% $h 16 8 (BitVec.ofInt 64 $b)
    go_step $text:ident $run:ident [$top:term, $self:term, $one:term]
    refine ⟨($h).get $user 16 8 (by decide), ?_⟩))

/-- `numeric_answer user h deep run S e value` ends the block at the call of
PushInt that returns to the offset `e`. The proof `value` is about the pushed
number. -/
macro (name := numericAnswer) "numeric_answer " user:ident h:ident deep:ident run:ident S:num e:num
    value:term:max : tactic =>
  `(tactic| (
    exact ⟨($h).get $user $S 8 (by decide), ($h).below $user $deep, by dsimp only; decide, _,
      .refl, $e, by decide, _, $h,
      ⟨⟨by dsimp only; decide, rfl, ($run).thread, ($run).low, ($run).high⟩, rfl⟩, rfl,
      $value⟩))

end BtcLean.Impl.ISA.X86.Numeric
