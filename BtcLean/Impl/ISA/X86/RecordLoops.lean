import BtcLean.Impl.ISA.X86.FrameCopy
import BtcLean.Impl.ISA.X86.TapscriptClear

/-!
  # The loops over a verifier record in btcd's frames on x86-64

  An opcode of btcd that checks a tapscript signature clears a record of 288
  bytes, and later copies such a record twice. For each of these steps the
  compiler emits a loop of four rounds with 64 bytes each and separate moves for
  the last 32 bytes. The opcodes differ only in the places of the records, in the
  registers and in the addresses of the code.

  Checked claims:
  * A loop of four rounds ends if each round makes one step.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Taproot (Copied)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {s : State} {R : Nat → State → Prop}

/-- A loop of four rounds. -/
theorem fourRounds (step : ∀ t n, n < 4 → R n t → CheckedArrives p t (R (n + 1))) (h : R 0 s) :
    Served p lib (R 4) s :=
  .block (step s 0 (by decide) h) fun t h => .block (step t 1 (by decide) h) fun t h =>
    .block (step t 2 (by decide) h) fun t h => .block (step t 3 (by decide) h) fun _ h => .done h

/-- The loop that clears the record at the offset `to_` is after `n` rounds. The
register `a` holds the address and `c` counts down. All other registers have
their values `r` from before the loop. -/
def Filling (top : Nat) (area : List (Nat × Nat)) (p : Permissions) (H : GoHeap) (sp g : Word)
    (depth : Nat) (I : Word → Prop) (start first : Memory) (l : Fields) (cost a c : Nat)
    (r : Nat → Word) (to_ : Nat) (loop done : Word) (n : Nat) (s : State) : Prop :=
  ReadyIn top area p H sp g depth I start first (Runs (if n = 4 then done else loop) sp g) l cost
      s ∧
    (∀ k, k ≠ a → k ≠ c → s.regs k = r k) ∧ s.regs a = sp + word (to_ + 64 * n) ∧
    s.regs c = word (4 - n)

/-- One round of the loop clears 64 bytes, moves the address and counts down. -/
macro "fill_round " user:ident h:ident code:ident o0:num o1:num o2:num o3:num : tactic =>
  `(tactic|
    (obtain ⟨ready, keep, at_, count⟩ := $h
     have run := ready.run
     refine from_pc (run.pc.trans (ite_eq_right (by decide))) ?_
     have text := ($code).now ready.locals.frame
     have ex := ($code).1
     have seat := ready.locals
     dsimp only at text ex
     clear_step $user seat text $code at_ $o0
     clear_step $user seat text $code at_ $o1
     clear_step $user seat text $code at_ $o2
     clear_step $user seat text $code at_ $o3
     x86_block text
     simp only [at_, count]
     exact ⟨by dsimp only; decide, _, .refl,
       ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, seat⟩,
       fun k na nc => by simp [X86.put, na, nc, keep k na nc],
       by simp [X86.put, word, BitVec.add_assoc], by simp [X86.put, word]⟩))

/-- A loop that copies a record from the offset `src` to the offset `dst` is
after `n` rounds. The constructor returned the error `e`, `v`. -/
def Moving (top : Nat) (area : List (Nat × Nat)) (p : Permissions) (H : GoHeap) (sp g : Word)
    (depth : Nat) (I : Word → Prop) (start first : Memory) (l : Fields) (e v : Word)
    (src dst : Nat) (m0 : Memory) (loop done : Word) (n : Nat) (s : State) : Prop :=
  ReadyIn top area p H sp g depth I start first (Runs (if n = 4 then done else loop) sp g) l 0 s ∧
    Copied sp src dst m0 s.mem (2 * (4 * n)) ∧ (s.regs 0 = e ∧ s.regs 3 = v) ∧
    s.regs 10 = sp + word (src + 64 * n) ∧ s.regs 2 = sp + word (dst + 64 * n) ∧
    s.regs 11 = word (4 - n)

/-- One vector load and store of a copy. -/
macro "move_step " user:ident seat:ident moved:ident text:ident code:ident from_:ident
    at_:ident k:num : tactic =>
  `(tactic|
    (x86_block $text
     simp only [zeroAdd, addZero, $from_:ident, $at_:ident]
     refine copyPair (k := $k) $user $seat $moved $code (of_decide_eq_true rfl) (by decide)
       (by decide) (by simp only [word]; try bv_decide) (by simp only [word]; try bv_decide)
       (by simp only [word]; try bv_decide)
       (congrArg (readLE _ · 8) (by simp only [word]; try bv_decide))
       (congrArg (readLE _ · 8) (by simp only [word]; try bv_decide))
       fun _ $seat $moved $text => ?_))

/-- One round of a copy moves 64 bytes and both addresses, and counts down. -/
macro "move_round " user:ident h:ident code:ident k0:num k1:num k2:num k3:num : tactic =>
  `(tactic|
    (obtain ⟨ready, moved, err, from_, at_, count⟩ := $h
     have run := ready.run
     refine from_pc (run.pc.trans (ite_eq_right (by decide))) ?_
     have text := ($code).now ready.locals.frame
     have ex := ($code).1
     have seat := ready.locals
     dsimp only at text ex
     move_step $user seat moved text $code from_ at_ $k0
     move_step $user seat moved text $code from_ at_ $k1
     move_step $user seat moved text $code from_ at_ $k2
     move_step $user seat moved text $code from_ at_ $k3
     x86_block text
     simp only [from_, at_, count]
     exact ⟨by dsimp only; decide, _, .refl,
       ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, seat⟩, moved, err,
       by simp [X86.put, word, BitVec.add_assoc], by simp [X86.put, word, BitVec.add_assoc],
       by simp [X86.put, word]⟩))

end BtcLean.Impl.ISA.X86.Taproot
