import BtcLean.Impl.ISA.RV64.LeafCommit

/-!
  # The verdict of btcd's leaf commitment check on RV64

  The last part of verifyTaprootLeafCommitmentFields compares the computed key
  with the witness program and the parity with the one in the control block.
  Each mismatch builds an error of its own in the frame, and runtime.convT
  copies it to the heap.

  Checked claims:
  * The function returns a null error after both comparisons succeed.
  * Every other branch returns an error whose type word is not zero.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The known words before the comparison: the computed key and the saved
words. -/
abbrev readyFields (link : Word) (r w : Nat → Word) (data odd : Word) : Fields :=
  quad 95 w ++ keyedFields link r 0 data odd

variable {p : Permissions} {H : GoHeap} {sp g link odd : Word} {depth cost : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {l : Fields} {r w : Nat → Word}

/-- A witness program of another length does not match. -/
theorem commitLength (code : Linked p I start (commit, btcdRV64VerifyTaprootLeafCommitment))
    (h : InCommit p H sp g depth I start first (commit + 376) l cost s) (fine : s.regs 11 = 0)
    (at_ : (224, 8, r 12) ∈ l) (long : r 12 ≠ 32) :
    CheckedArrives p s fun u => InCommit p H sp g depth I start first (commit + 494) l cost u := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 224) 8 = r 12 := h.know (224, 8, _) at_
  have apart : r 12 + -32 ≠ 0 := fun eq => long (by
    rwa [BitVec.add_neg_eq_sub, BitVec.sub_eq_iff_eq_add, show 0 + 32 = (32 : Word) from rfl] at eq)
  rv_window text ex
  rw [ite_eq_right (by rw [fine]; decide)]
  rv_window text ex
  simp only [h.stack, a0]
  refine ⟨h.get (by decide), ?_⟩
  rw [ite_eq_left (by simpa using apart)]
  exact ⟨_, .refl, h.goto ⟨by dsimp only; decide, h.stack, h.thread⟩ rfl⟩

/-- The function compares the computed key with a witness program of 32
bytes. -/
theorem commitCompare (code : Linked p I start (commit, btcdRV64VerifyTaprootLeafCommitment))
    (h : InCommit p H sp g depth I start first (commit + 376) l cost s) (fine : s.regs 11 = 0)
    (size : (224, 8, r 12) ∈ l) (ptr : (216, 8, r 11) ∈ l) (fits : r 12 = 32) :
    CheckedArrives p s fun u =>
      InCommit p H sp g depth I start first btcdRV64MemEqualTrampolineBase l cost u ∧
        u.regs 1 = commit + 402 ∧ u.regs 10 = sp + word 95 ∧ u.regs 11 = r 11 ∧
        u.regs 12 = word 32 ∧ u.mem = s.mem := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 224) 8 = r 12 := h.know (224, 8, _) size
  have a1 : readLE s.mem (sp + 216) 8 = r 11 := h.know (216, 8, _) ptr
  rv_window text ex
  rw [ite_eq_right (by rw [fine]; decide)]
  rv_window text ex
  simp only [h.stack, a0, fits]
  refine ⟨h.get (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_window text ex
  simp only [h.stack, a1]
  exact ⟨h.get (by decide), _, .refl, h.goto ⟨by dsimp only; decide, h.stack, h.thread⟩ rfl,
    by change _ + _ = _; decide, rfl, rfl, rfl, rfl⟩

/-- A different key does not match. -/
theorem commitDiffer (code : Linked p I start (commit, btcdRV64VerifyTaprootLeafCommitment))
    (h : InCommit p H sp g depth I start first (commit + 402) l cost s) (no : s.regs 10 = 0) :
    CheckedArrives p s fun u => InCommit p H sp g depth I start first (commit + 494) l cost u := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  rw [ite_eq_left (by rw [no]; decide)]
  exact ⟨_, .refl, h.goto ⟨by dsimp only; decide, h.stack, h.thread⟩ rfl⟩

/-- For equal keys the parity decides. -/
theorem commitParity (code : Linked p I start (commit, btcdRV64VerifyTaprootLeafCommitment))
    (h : InCommit p H sp g depth I start first (commit + 402) l cost s) (yes : s.regs 10 = 1)
    (data : Span (fun x => p.readable x ∧ I x) (r 10) 56) (line : (r 10).toNat % 8 = 0)
    (place : (208, 8, r 10) ∈ l) (bit : (127, 1, odd) ∈ l) :
    CheckedArrives p s fun u => InCommit p H sp g depth I start first
      (if readLE start (r 10 + word 24) 1 = odd then commit + 480 else commit + 424) l cost u := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 208) 8 = r 10 := h.know (208, 8, _) place
  have a1 : readLE s.mem (sp + 127) 1 = odd := h.know (127, 1, _) bit
  have b0 := fieldRead h.locals.frame data line 24 1
  rv_window text ex
  rw [ite_eq_right (by rw [yes]; decide)]
  rv_window text ex
  simp only [h.stack, a0, a1]
  rw [show readLE s.mem (r 10 + 24) 1 = _ from b0.2]
  refine ⟨h.get (by decide), b0.1, h.get (by decide), _, .refl,
    h.goto ⟨?_, h.stack, h.thread⟩ rfl⟩
  dsimp only
  simp only [beq_iff_eq]
  rfl

/-- The function accepts. -/
theorem commitAccept (code : Linked p I start (commit, btcdRV64VerifyTaprootLeafCommitment))
    (h : InCommit p H sp g depth I start first (commit + 480) l cost s) (at_ : (0, 8, link) ∈ l)
    (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun u => u.pc = link ∧ u.regs 2 = sp + 200 ∧ u.regs 27 = g ∧
      u.regs 10 = 0 ∧ u.mem = s.mem := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  obtain ⟨get, cell⟩ := h.linkGet at_ (by decide)
  rv_window text ex
  simp only [h.stack, cell]
  exact ⟨get, even, trivial, h.thread, trivial⟩

/-- The four places at which the function builds an error, each with the end
of its branch. -/
def errorPlaces : List (Nat × Nat) := [(424, 460), (494, 530), (564, 600), (620, 656)]

/-- The function builds an error. -/
theorem commitError {k : Nat × Nat}
    (code : Linked p I start (commit, btcdRV64VerifyTaprootLeafCommitment))
    (h : InCommit p H sp g depth I start first (commit + word k.1) l cost s)
    (place : k ∈ errorPlaces) (at_ : (0, 8, link) ∈ l) :
    CheckedArrives p s fun u =>
      InCommit p H sp g depth I start first btcdRV64ConvTTrampolineBase [(0, 8, link)] cost u ∧
        u.regs 1 = commit + word k.2 ∧ u.regs 10 = btcdRV64ScriptErrorTypeBase ∧
        u.regs 11 = sp + word 176 := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  have seat := h.locals.forget (l' := [(0, 8, link)]) (by simpa using at_)
  dsimp only at text ex
  simp only [errorPlaces, List.mem_cons, List.not_mem_nil, or_false] at place
  rcases place with rfl | rfl | rfl | rfl <;>
  · dsimp only [word]
    rv_window text ex
    simp only [h.stack]
    refine put seat code 176 8 (of_decide_eq_true rfl) (by decide) (by decide)
      (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
    rv_window text ex
    simp only [h.stack]
    refine put (seat.forget fun _ => .tail _) code 184 8 (of_decide_eq_true rfl) (by decide)
      (by decide) (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
    rv_window text ex
    simp only [h.stack]
    refine put (seat.forget fun _ => .tail _) code 192 8 (of_decide_eq_true rfl) (by decide)
      (by decide) (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
    rv_window text ex
    exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat.forget fun _ => .tail _⟩,
      by change _ + _ = _; decide, by change _ + _ = _; decide, congrArg (· + word 176) h.stack⟩

/-- The function returns the error that it built. -/
theorem commitReject {k : Nat × Nat}
    (code : Linked p I start (commit, btcdRV64VerifyTaprootLeafCommitment))
    (h : InCommit p H sp g depth I start first (commit + word k.2) l cost s)
    (place : k ∈ errorPlaces) (at_ : (0, 8, link) ∈ l) (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun u => u.pc = link ∧ u.regs 2 = sp + 200 ∧ u.regs 27 = g ∧
      u.regs 10 ≠ 0 ∧ u.mem = s.mem := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  obtain ⟨get, cell⟩ := h.linkGet at_ (by decide)
  simp only [errorPlaces, List.mem_cons, List.not_mem_nil, or_false] at place
  rcases place with rfl | rfl | rfl | rfl <;>
  · dsimp only [word]
    rv_window text ex
    simp only [h.stack, cell]
    exact ⟨get, even, trivial, h.thread, trivial⟩

end BtcLean.Impl.ISA.RV64.Taproot
