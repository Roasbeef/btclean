import BtcLean.Impl.ISA.X86.PayToHashGet
import BtcLean.Impl.ISA.X86.WitnessStartErrors

/-!
  # The item sizes of the new stack in verifyWitnessProgram on x86-64

  For version zero the function tests the size of each item of the new stack.

  Checked claims:
  * It returns nil if each item has at most 520 bytes.
  * Otherwise it goes to its error return.
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

open BtcLean.Impl.ISA.X86.PayToHash.Get (word_int)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g link dst : Word} {depth cost n i len : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {l : Fields}

/-- The loop starts at the first item. -/
theorem items_start (h : Kept p H layout sp g depth I start first l cost s.mem)
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram))
    (run : Runs (here + word 2106) sp g s) :
    CheckedArrives p s fun u => Runs (here + word 2130) sp g u ∧
      (u.regs 0 = s.regs 0 ∧ u.regs 1 = word 0 ∧ u.regs 3 = s.regs 3) ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 2130 run []
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩,
    ⟨rfl, (by decide : BitVec.zeroExtend 64 (BitVec.truncate 32 (0 : Word)) = word 0), rfl⟩, rfl⟩

/-- An item of at most 520 bytes passes. -/
theorem item_passes (h : Kept p H layout sp g depth I start first l cost s.mem)
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram))
    (run : Runs (here + word 2130) sp g s) (r0 : s.regs 0 = dst) (r1 : s.regs 1 = word i)
    (r3 : s.regs 3 = word n) (more : i < n) (few : n < 2 ^ 31)
    (read : UserSpan p.readable (dst + 8) 8) (size : readLE s.mem (dst + 8) 8 = word len)
    (small : len ≤ 520) :
    CheckedArrives p s fun u => Runs (here + word 2130) sp g u ∧
      (u.regs 0 = dst + 24 ∧ u.regs 1 = word (i + 1) ∧ u.regs 3 = word n) ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 2130 run [r1, r3]
  rw [word_int (by omega), word_int (by omega), ite_eq_right (by simpa using more)]
  go_step text 2130 run [r0, size]
  refine ⟨read, ?_⟩
  rw [show (520 : Word) = word 520 from rfl, word_int (by omega), word_int (by omega),
    ite_eq_left (by simpa using small)]
  go_step text 2130 run [r1]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩,
    ⟨rfl, by simp [put, word, BitVec.ofNat_add], r3⟩, rfl⟩

/-- A longer item is an error. -/
theorem item_fails (h : Kept p H layout sp g depth I start first l cost s.mem)
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram))
    (run : Runs (here + word 2130) sp g s) (r0 : s.regs 0 = dst) (r1 : s.regs 1 = word i)
    (r3 : s.regs 3 = word n) (more : i < n) (few : n < 2 ^ 31)
    (read : UserSpan p.readable (dst + 8) 8) (size : readLE s.mem (dst + 8) 8 = word len)
    (big : 520 < len) (small : len < 2 ^ 63) :
    CheckedArrives p s fun u => Runs (here + word 2148) sp g u ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 2148 run [r1, r3]
  rw [word_int (by omega), word_int (by omega), ite_eq_right (by simpa using more)]
  go_step text 2148 run [r0, size]
  refine ⟨read, ?_⟩
  rw [show (520 : Word) = word 520 from rfl, word_int (by omega), word_int (by omega),
    ite_eq_right (by simpa using big)]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl⟩

/-- After the last item the function returns nil. -/
theorem items_done (h : Kept p H layout sp g depth I start first [(384, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + word 2130) sp g s)
    (r1 : s.regs 1 = word n) (r3 : s.regs 3 = word n) :
    CheckedArrives p s fun u => Runs link (sp + word 392) g u ∧
      (u.regs 0 = 0 ∧ u.regs 3 = 0) ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r1, r3]
  rw [ite_eq_left (by simp)]
  go_step text run [show readLE s.mem (sp + 384#64) 8 = link from known% h 384 8 link]
  exact ⟨h.get user 376 8 (by decide), h.get user 384 8 (by decide), canonical,
    rfl, rfl, run.thread, run.low, run.high⟩

/-- The address of the next header. -/
theorem next_item (i : Nat) : dst + word (24 * i) + 24 = dst + word (24 * (i + 1)) := by
  simp only [word]
  bv_omega

/-- The loop returns nil if the items that are left are small. Otherwise it goes
to the error return. -/
theorem items_run (h : Kept p H layout sp g depth I start first [(384, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (few : n < 2 ^ 31) (size : Nat → Nat)
    (read : ∀ x, x < n → UserSpan p.readable (dst + word (24 * x) + 8) 8 ∧
      readLE s.mem (dst + word (24 * x) + 8) 8 = word (size x) ∧ size x < 2 ^ 63) (j : Nat) :
    ∀ (i : Nat) (t : State), i + j = n → Runs (here + word 2130) sp g t → t.mem = s.mem →
      t.regs 0 = dst + word (24 * i) → t.regs 1 = word i → t.regs 3 = word n →
      (∀ x, x < i → size x ≤ 520) →
      CheckedArrives p t fun u => u.mem = s.mem ∧
        ((Runs link (sp + word 392) g u ∧ (u.regs 0 = 0 ∧ u.regs 3 = 0) ∧
            ∀ x, x < n → size x ≤ 520) ∨
          (Runs (here + word 2148) sp g u ∧ ∃ x, x < n ∧ 520 < size x)) := by
  induction j with
  | zero =>
    intro i t eq run same _ r1 r3 past
    obtain rfl : i = n := eq
    exact arrives_mono (items_done (same ▸ h) code user canonical run r1 r3)
      fun u ⟨run, nil, still⟩ => ⟨still.trans same, .inl ⟨run, nil, past⟩⟩
  | succ j next =>
    intro i t eq run same r0 r1 r3 past
    have lt : i < n := by omega
    have ⟨span, len, small⟩ := read i lt
    rw [← same] at len
    by_cases le : size i ≤ 520
    · refine arrives_bind (item_passes (same ▸ h) code run r0 r1 r3 lt few span len le)
        fun u ⟨run, ⟨u0, u1, u3⟩, still⟩ => ?_
      refine next (i + 1) u (by omega) run (still.trans same) (u0.trans (next_item i)) u1 u3
        fun x lt => ?_
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
      · exact past x lt
      exact le
    exact arrives_mono (item_fails (same ▸ h) code run r0 r1 r3 lt few span len (by omega) small)
      fun u ⟨run, still⟩ => ⟨still.trans same, .inr ⟨run, i, lt, by omega⟩⟩

end BtcLean.Impl.ISA.X86.WitnessStart
