import BtcLean.Impl.ISA.RV64.FrameCopy
import BtcLean.Impl.ISA.RV64.JoinWindow

/-!
  # The loops over a verifier record in btcd's frames on RV64

  An opcode of btcd that checks a tapscript signature clears a record of 288
  bytes, and later copies such a record twice. For each of these steps the
  compiler emits a loop of four rounds with 64 bytes each and separate moves for
  the last 32 bytes. The opcodes differ only in the places of the records and in
  the addresses of the code.

  Checked claims:
  * A loop of four rounds ends if each round makes one step.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Taproot (Copied)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {s : State} {R : Nat → State → Prop}

/-- A loop of four rounds. -/
theorem fourRounds (step : ∀ t n, n < 4 → R n t → CheckedArrives p t (R (n + 1))) (h : R 0 s) :
    Served p lib (R 4) s :=
  .block (step s 0 (by decide) h) fun t h => .block (step t 1 (by decide) h) fun t h =>
    .block (step t 2 (by decide) h) fun t h => .block (step t 3 (by decide) h) fun _ h => .done h

/-- The loop that clears the record at the offset `to_` is after `n` rounds.
Only X6 differs from the registers `r` before the loop. -/
def Filling (top : Nat) (area : List (Nat × Nat)) (p : Permissions) (H : GoHeap) (sp g : Word)
    (depth : Nat) (I : Word → Prop) (start first : Memory) (l : Fields) (cost : Nat)
    (r : Nat → Word) (to_ : Nat) (loop done : Word) (n : Nat) (s : State) : Prop :=
  ReadyIn top area p H sp g depth I start first (if n = 4 then done else loop) l cost s ∧
    (∀ k, k ≠ 6 → s.regs k = r k) ∧ s.regs 6 = sp + word (to_ + 64 * n) ∧
    r 7 = sp + word (to_ + 256)

/-- One round of the loop clears 64 bytes, moves the address and compares it. -/
macro "rv_fill_round " h:ident code:ident o0:num o1:num o2:num o3:num o4:num o5:num o6:num
    o7:num : tactic =>
  `(tactic|
    (obtain ⟨ready, keep, at_, last⟩ := $h
     refine from_pc (ready.pc.trans (ite_eq_right (by decide))) ?_
     have text := ($code).now ready.locals.frame
     have ex := ($code).1
     have seat := ready.locals
     dsimp only at text ex
     rv_clear_step seat text ex $code at_ $o0
     rv_clear_step seat text ex $code at_ $o1
     rv_clear_step seat text ex $code at_ $o2
     rv_clear_step seat text ex $code at_ $o3
     rv_clear_step seat text ex $code at_ $o4
     rv_clear_step seat text ex $code at_ $o5
     rv_clear_step seat text ex $code at_ $o6
     rv_clear_step seat text ex $code at_ $o7
     rv_window text ex
     simp only [at_, (keep 7 (by decide)).trans last]
     refine ⟨_, .refl, ⟨?_, ready.stack, ready.thread, seat⟩, fun k ne => by
       simp [put_apply, ne, keep k ne], by
       simp [Btcd.RiscV.put, word, BitVec.add_assoc], last⟩))

/-- A loop that copies a record from the offset `src` to the offset `dst` is
after `n` rounds. The constructor returned the error `e`. -/
def Moving (top : Nat) (area : List (Nat × Nat)) (p : Permissions) (H : GoHeap) (sp g : Word)
    (depth : Nat) (I : Word → Prop) (start first : Memory) (l : Fields) (e : Word)
    (src dst : Nat) (m0 : Memory) (loop done : Word) (n : Nat) (s : State) : Prop :=
  ReadyIn top area p H sp g depth I start first (if n = 4 then done else loop) l 0 s ∧
    Copied sp src dst m0 s.mem (8 * n) ∧ s.regs 10 = e ∧
    s.regs 8 = sp + word (src + 64 * n) ∧ s.regs 7 = sp + word (dst + 64 * n) ∧
    s.regs 6 = sp + word (src + 256)

/-- One load and store of a copy. -/
macro "rv_move_step " seat:ident moved:ident text:ident ex:ident code:ident from_:ident
    at_:ident k:num : tactic =>
  `(tactic|
    (rv_window $text $ex
     simp only [$from_:ident, $at_:ident]
     refine copyWord (k := $k) $seat $moved $code (of_decide_eq_true rfl) (by decide)
       (by decide) (by decide) (by decide) (by simp only [word]; try bv_decide)
       (by simp only [word]; try bv_decide) rfl fun _ $seat $moved $text => ?_))

/-- One round of a copy moves 64 bytes and both addresses, and compares. -/
macro "rv_move_round " h:ident code:ident k0:num k1:num k2:num k3:num k4:num k5:num k6:num
    k7:num : tactic =>
  `(tactic|
    (obtain ⟨ready, moved, err, from_, at_, last⟩ := $h
     refine from_pc (ready.pc.trans (ite_eq_right (by decide))) ?_
     have text := ($code).now ready.locals.frame
     have ex := ($code).1
     have seat := ready.locals
     dsimp only at text ex
     rv_move_step seat moved text ex $code from_ at_ $k0
     rv_move_step seat moved text ex $code from_ at_ $k1
     rv_move_step seat moved text ex $code from_ at_ $k2
     rv_move_step seat moved text ex $code from_ at_ $k3
     rv_move_step seat moved text ex $code from_ at_ $k4
     rv_move_step seat moved text ex $code from_ at_ $k5
     rv_move_step seat moved text ex $code from_ at_ $k6
     rv_move_step seat moved text ex $code from_ at_ $k7
     rv_window text ex
     simp only [from_, at_, last]
     refine ⟨_, .refl, ⟨?_, ready.stack, ready.thread, seat⟩, moved, err, by
       simp [Btcd.RiscV.put, word, BitVec.add_assoc], by
       simp [Btcd.RiscV.put, word, BitVec.add_assoc], last⟩))

/-- The loop goes back after one of the first three rounds. -/
macro (name := loopOn) "loop_on" : tactic =>
  `(tactic|
    (dsimp only
     rw [ite_eq_left (by simp only [word]; bv_decide)]
     decide))

/-- The loop ends after the last round. -/
macro (name := loopOut) "loop_out" : tactic =>
  `(tactic|
    (dsimp only
     rw [ite_eq_right (by simp only [word]; bv_decide)]
     decide))

end BtcLean.Impl.ISA.RV64.Taproot
