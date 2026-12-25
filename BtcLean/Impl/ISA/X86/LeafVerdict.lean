import BtcLean.Impl.ISA.X86.LeafCommit

/-!
  # The verdict of btcd's leaf commitment check on x86-64

  With an output key, verifyTaprootLeafCommitmentFields compares the length of
  the witness program, then its bytes and then the parity. This module covers
  the comparisons, the four branches that build an error and the returns.

  Checked claims:
  * Only a program of 32 bytes reaches the comparison of bytes.
  * The function accepts exactly if the bytes and the parity are equal.
  * Every branch that builds an error returns it.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g link odd : Word} {depth cost : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {l : Fields} {r : Nat → Word}

/-- A witness program of another length does not match. -/
theorem commitLength (user : Canonical p)
    (code : Linked p I start (commit, btcdAMD64VerifyTaprootLeafCommitment))
    (h : InCommit p H sp g depth I start first (Runs (commit + 330) sp g) l cost s)
    (fine : s.regs 3 = 0) (at_ : (224, 8, r 1) ∈ l) (long : r 1 ≠ 32) :
    CheckedArrives p s fun u =>
      InCommit p H sp g depth I start first (Runs (commit + 500) sp g) l cost u := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 224) 8 = r 1 := h.know (224, 8, _) at_
  x86_block text
  rw [ite_eq_right (by simp [fine])]
  x86_block text
  simp only [zeroAdd, run.stack, a0]
  refine ⟨h.get user (by decide), ?_⟩
  rw [ite_eq_left (by simpa using long)]
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, h.locals⟩⟩

/-- The function compares the computed key with a witness program of 32
bytes. -/
theorem commitCompare (user : Canonical p)
    (code : Linked p I start (commit, btcdAMD64VerifyTaprootLeafCommitment))
    (h : InCommit p H sp g depth I start first (Runs (commit + 330) sp g) l cost s)
    (deep : 8 ≤ depth) (fine : s.regs 3 = 0) (size : (224, 8, r 1) ∈ l) (ptr : (216, 8, r 3) ∈ l)
    (fits : r 1 = 32) :
    CheckedArrives p s fun u =>
      InCommit p H sp g depth I start first (Calls btcdAMD64MemEqualBase (commit + 383) sp g) l
        cost u ∧ u.regs 0 = s.regs 11 ∧ u.regs 3 = r 3 ∧ u.regs 1 = word 32 := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 224) 8 = r 1 := h.know (224, 8, _) size
  have a1 : readLE s.mem (sp + 216) 8 = r 3 := h.know (216, 8, _) ptr
  x86_block text
  rw [ite_eq_right (by simp [fine])]
  x86_block text
  simp only [zeroAdd, run.stack, a0, fits]
  refine ⟨h.get user (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block text
  simp only [zeroAdd, run.stack, a1]
  exact ⟨h.get user (by decide), below user h.locals.frame deep, by dsimp only; decide, _, .refl,
    .asked h.locals deep (enters% run) (by decide), rfl, rfl, rfl⟩

/-- A different key does not match. -/
theorem commitDiffer
    (code : Linked p I start (commit, btcdAMD64VerifyTaprootLeafCommitment))
    (h : InCommit p H sp g depth I start first (Runs (commit + 383) sp g) l cost s)
    (no : (s.regs 0).truncate 8 = 0#8) :
    CheckedArrives p s fun u =>
      InCommit p H sp g depth I start first (Runs (commit + 500) sp g) l cost u := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  x86_block text
  rw [ite_eq_left (by rw [no]; decide)]
  x86_block text 500
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, h.locals⟩⟩

/-- For equal keys the parity decides. -/
theorem commitParity (user : Canonical p)
    (code : Linked p I start (commit, btcdAMD64VerifyTaprootLeafCommitment))
    (h : InCommit p H sp g depth I start first (Runs (commit + 383) sp g) l cost s)
    (yes : (s.regs 0).truncate 8 = 1#8) (data : Span (fun x => p.readable x ∧ I x) (r 0) 56)
    (place : (208, 8, r 0) ∈ l) (bit : (119, 1, odd) ∈ l) (small : odd &&& 0xff = odd) :
    CheckedArrives p s fun u => InCommit p H sp g depth I start first
      (Runs (if readLE start (r 0 + word 24) 1 = odd then commit + 484 else commit + 406) sp g) l
        cost u := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 208) 8 = r 0 := h.know (208, 8, _) place
  have a1 : readLE s.mem (sp + 119) 1 = odd := h.know (119, 1, _) bit
  have b0 := fieldRead user h.locals.frame data 24 1
  x86_block text
  rw [ite_eq_right (by rw [yes]; decide)]
  x86_block text
  simp only [zeroAdd, run.stack, a0, a1]
  rw [show readLE s.mem (r 0 + 24) 1 = _ from b0.2]
  have width : readLE start (r 0 + word 24) 1 &&& 0xff = readLE start (r 0 + word 24) 1 := by
    simp only [readLE]
    bv_decide
  generalize readLE start (r 0 + word 24) 1 = x at width ⊢
  have same : (x <<< 56 == odd <<< 56) = true ↔ x = odd := by
    rw [beq_iff_eq]
    constructor <;> intro eq
    · bv_decide
    rw [eq]
  refine ⟨h.get user (by decide), h.get user (by decide), b0.1, ?_⟩
  simp only [same]
  split <;>
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, h.locals⟩⟩

/-- The function accepts. -/
theorem commitAccept (user : Canonical p)
    (code : Linked p I start (commit, btcdAMD64VerifyTaprootLeafCommitment))
    (h : InCommit p H sp g depth I start first (Runs (commit + 484) sp g) l cost s)
    (at_ : (200, 8, link) ∈ l) (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun u => Runs link (sp + word 208) g u ∧ u.regs 0 = 0 ∧ u.mem = s.mem := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have back : readLE s.mem (sp + 200) 8 = link := h.know (200, 8, _) at_
  have g0 := h.get user (q := 192) (k := 8) (by decide)
  have g1 := h.get user (q := 200) (k := 8) (by decide)
  x86_block text
  simp only [run.stack]
  exact ⟨g0, g1, (congrArg BitVec.toNat back).trans_lt canonical, back, rfl, run.thread, run.low,
    run.high⟩

/-- The four places at which the function builds an error, each with the end
of its branch. -/
def errorPlaces : List (Nat × Nat) := [(406, 465), (500, 559), (593, 652), (671, 730)]

/-- The function builds an error. -/
theorem commitError {k : Nat × Nat} (user : Canonical p)
    (code : Linked p I start (commit, btcdAMD64VerifyTaprootLeafCommitment))
    (h : InCommit p H sp g depth I start first (Runs (commit + word k.1) sp g) l cost s)
    (deep : 8 ≤ depth) (place : k ∈ errorPlaces) (at_ : (200, 8, link) ∈ l) :
    CheckedArrives p s fun u =>
      InCommit p H sp g depth I start first (Calls btcdAMD64ConvTBase (commit + word k.2) sp g)
        [(200, 8, link)] cost u ∧ u.regs 0 = btcdAMD64ScriptErrorTypeBase ∧
        u.regs 3 = sp + word 168 := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  have seat := h.locals.forget (l' := [(200, 8, link)]) (by simpa using at_)
  dsimp only at text ex
  simp only [errorPlaces, List.mem_cons, List.not_mem_nil, or_false] at place
  rcases place with rfl | rfl | rfl | rfl <;>
  · dsimp only [word]
    x86_block text
    simp only [zeroAdd, run.stack]
    refine put user seat code 168 8 (of_decide_eq_true rfl) (by decide)
      (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
    x86_block text
    simp only [zeroAdd, run.stack]
    refine put user (seat.forget fun _ => .tail _) code 176 8 (of_decide_eq_true rfl) (by decide)
      (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
    x86_block text
    simp only [zeroAdd, run.stack]
    refine put user (seat.forget fun _ => .tail _) code 184 8 (of_decide_eq_true rfl) (by decide)
      (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
    x86_block text
    simp only [zeroAdd, run.stack]
    exact ⟨below user seat.frame deep, by dsimp only; decide, _, .refl,
      .asked (seat.forget fun _ => .tail _) deep (enters% run) (by decide),
      by change _ + _ = _; decide, rfl⟩

/-- The function returns the error that it built. -/
theorem commitReject {k : Nat × Nat} (user : Canonical p)
    (code : Linked p I start (commit, btcdAMD64VerifyTaprootLeafCommitment))
    (h : InCommit p H sp g depth I start first (Runs (commit + word k.2) sp g) l cost s)
    (place : k ∈ errorPlaces) (at_ : (200, 8, link) ∈ l) (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun u => Runs link (sp + word 208) g u ∧ u.regs 0 ≠ 0 ∧ u.mem = s.mem := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have back : readLE s.mem (sp + 200) 8 = link := h.know (200, 8, _) at_
  have g0 := h.get user (q := 192) (k := 8) (by decide)
  have g1 := h.get user (q := 200) (k := 8) (by decide)
  simp only [errorPlaces, List.mem_cons, List.not_mem_nil, or_false] at place
  rcases place with rfl | rfl | rfl | rfl <;>
  · dsimp only [word]
    x86_block text
    simp only [run.stack]
    exact ⟨g0, g1, (congrArg BitVec.toNat back).trans_lt canonical, back, rfl, run.thread, run.low,
      run.high⟩

end BtcLean.Impl.ISA.X86.Taproot
