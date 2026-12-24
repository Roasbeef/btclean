import BtcLean.Impl.ISA.RV64.JoinWindow
import BtcLean.Impl.ISA.RV64.LeafHash
import BtcLean.Impl.ISA.RV64.LoopFrame
import BtcLean.Impl.ISA.RV64.TreeSteps

/-!
  # The blocks of btcd's leaf commitment check on RV64

  verifyTaprootLeafCommitmentFields computes the Merkle root, tweaks the
  internal key by it and compares the result with the witness program and with
  the parity in the control block. This module covers the code up to the
  comparisons.

  Checked claims:
  * Each block between two calls sets the argument registers of the next call.
  * If there is no output key, then every path returns an error.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The parts of the stack that the function may change. -/
def commitArea : List (Nat × Nat) := [(0, 200), (208, 56)]

/-- The linked address of the function. -/
abbrev commit : Word := btcdRV64VerifyTaprootLeafCommitmentBase

/-- The words that the function saves: its link and the arguments. -/
abbrev commitFields (link : Word) (r : Nat → Word) : Fields :=
  [(216, 8, r 11), (224, 8, r 12), (208, 8, r 10), (240, 8, r 14), (0, 8, link)]

/-- The words that the function saves after the call of TaprootOutputKey: the
two words of the error and the parity. -/
abbrev keyedFields (link : Word) (r : Nat → Word) (err data odd : Word) : Fields :=
  (168, 8, data) :: (127, 1, odd) :: (160, 8, err) :: commitFields link r

/-- The first word of an error that errors.New made. -/
abbrev errorTag : Word := 0x5d5208

/-- The state of the function in its frame. -/
abbrev InCommit := ReadyIn 264 commitArea

variable {p : Permissions} {H : GoHeap} {S sp g link src err data odd : Word} {D depth cost n : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {l : Fields} {r : Nat → Word}

/-- The current words at a place in the frame are known words. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Taproot.ReadyIn.known {a : Word} {top : Nat}
    {area : List (Nat × Nat)} (h : ReadyIn top area p H sp g depth I start first a l cost s)
    (o : Nat) (inner : o + 32 ≤ top) :
    ReadyIn top area p H sp g depth I start first a (quad o (words s.mem (sp + word o)) ++ l) cost
      s := by
  have at_ (i : Nat) : readLE s.mem (sp + word (o + 8 * i)) 8 = words s.mem (sp + word o) i := by
    rw [words, BitVec.add_assoc]
    exact congrArg (fun x => readLE s.mem (sp + x) 8) (BitVec.ofNat_add _ _)
  have cases_ {q : Nat × Nat × Word} (mem : q ∈ quad o (words s.mem (sp + word o)) ++ l) :
      q ∈ l ∨ ∃ i, i < 4 ∧ q = (o + 8 * i, 8, words s.mem (sp + word o) i) := by
    rcases List.mem_append.mp mem with mem | mem
    · simp only [quad, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl
      exacts [.inr ⟨0, by decide, rfl⟩, .inr ⟨1, by decide, rfl⟩, .inr ⟨2, by decide, rfl⟩,
        .inr ⟨3, by decide, rfl⟩]
    exact .inl mem
  refine { h with locals := { h.locals with holds := fun q mem => ?_, inside := fun q mem => ?_ } }
  · rcases cases_ mem with mem | ⟨i, _, rfl⟩
    exacts [h.locals.holds q mem, at_ i]
  · rcases cases_ mem with mem | ⟨i, small, rfl⟩
    · exact h.locals.inside q mem
    dsimp only
    omega

/-- A field of the parsed control block has its first value. -/
theorem fieldRead (f : GoFrame p H ⟨sp, depth, n⟩ g I start first)
    (data : Span (fun x => p.readable x ∧ I x) src 56) (line : src.toNat % 8 = 0) (k size : Nat)
    (fits : k + size ≤ 56 := by decide) (even : size = 1 ∨ size = 8 ∧ k % 8 = 0 := by decide) :
    DataAccess p.readable (src + word k) size ∧
      readLE first (src + word k) size = readLE start (src + word k) size := by
  have part := data.field k size fits
  refine ⟨⟨?_, part.mono fun _ h => h.1⟩, f.read (part.mono fun _ h => h.2)⟩
  rcases even with rfl | ⟨rfl, even⟩
  · exact Nat.mod_one _
  rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
  omega

/-- The prologue saves the arguments and passes the leaf version, the path and
the script to the Merkle root. -/
theorem commitEnter (code : Linked p I start (commit, btcdRV64VerifyTaprootLeafCommitment))
    (h : GoLocals writerAssert p H ⟨S, D, 64⟩ g I start start [(8, 56)] [] 0 s.mem)
    (data : Span (fun x => p.readable x ∧ I x) (s.regs 10) 56)
    (line : (s.regs 10).toNat % 8 = 0)
    (deep : 200 ≤ D) (pc : s.pc = commit) (stack : s.regs 2 = S) (thread : s.regs 27 = g)
    (ret : s.regs 1 = link) :
    CheckedArrives p s fun u =>
      InCommit p H (S - word 200) g (D - 200) I start start btcdRV64TapscriptRootHashBase
        (commitFields link s.regs) 0 u ∧ u.regs 1 = commit + 82 ∧
        u.regs 10 = readLE start (s.regs 10 + word 25) 1 ∧
        u.regs 11 = readLE start (s.regs 10 + word 32) 8 ∧
        u.regs 12 = readLE start (s.regs 10 + word 40) 8 ∧
        u.regs 13 = readLE start (s.regs 10 + word 48) 8 ∧
        ∀ k, 14 ≤ k → k ≤ 16 → u.regs k = s.regs k := by
  refine from_pc pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have seat : GoLocals writerAssert p H ⟨S - word 200, D - 200, 264⟩ g I start start commitArea []
      0 s.mem := h.deeper (k := 200) deep rfl
  have base : S + -200 = S - word 200 := (BitVec.sub_eq_add_neg _ _).symm
  have low : (S + -72).toNat = S.toNat - 72 := by
    rw [show S + -72 = S - word 72 from (BitVec.sub_eq_add_neg _ _).symm]
    exact StackArea.below_nat (by omega)
  rv_window text ex
  simp only [stack, thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨⟨guard.1, guard.2.1⟩, ?_⟩
  rw [ite_eq_left (by rw [decide_eq_true_iff, low]; omega)]
  rv_window text ex
  simp only [stack, ret, base]
  refine linkPut seat code (List.forall_mem_nil _) (by decide) (by decide) fun m0 seat text => ?_
  rv_window text ex
  simp only [stack, ret, base]
  refine linkPut (seat.forget (List.forall_mem_nil _)) code (List.forall_mem_nil _) (by decide)
    (by decide) fun m1 seat text => ?_
  rv_window text ex
  refine put seat code 240 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  rv_window text ex
  refine put seat code 208 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_
  rv_window text ex
  refine put seat code 224 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m4 seat text => ?_
  rv_window text ex
  refine put seat code 216 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m5 seat text => ?_
  have a0 := fieldRead seat.frame data line 25 1
  have a1 := fieldRead seat.frame data line 32 8
  have a2 := fieldRead seat.frame data line 40 8
  have a3 := fieldRead seat.frame data line 48 8
  rv_window text ex
  refine ⟨a0.1, a1.1, a2.1, a3.1, _, .refl, ⟨by dsimp only; decide, rfl, thread, seat⟩,
    by change _ + _ = _; decide, ?_, a1.2, a2.2, a3.2, fun k low high => ?_⟩
  · exact a0.2
  interval_cases k <;> rfl

/-- The function tweaks the internal key by the root. -/
theorem commitKey (code : Linked p I start (commit, btcdRV64VerifyTaprootLeafCommitment))
    (h : InCommit p H sp g depth I start first (commit + 82) (commitFields link r) cost s)
    (data : Span (fun x => p.readable x ∧ I x) (r 10) 56) (line : (r 10).toNat % 8 = 0) :
    CheckedArrives p s fun u =>
      InCommit p H sp g depth I start first btcdRV64TaprootOutputKeyBase (commitFields link r) cost
        u ∧ u.regs 1 = commit + 112 ∧ u.mem = s.mem ∧ u.regs 10 = readLE start (r 10) 8 ∧
        u.regs 11 = readLE start (r 10 + word 8) 8 ∧
        u.regs 12 = readLE start (r 10 + word 16) 8 ∧ u.regs 13 = s.regs 10 ∧
        u.regs 14 = s.regs 11 ∧ u.regs 15 = s.regs 12 := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 208) 8 = r 10 := h.know (208, 8, _) (by simp)
  have b0 := fieldRead h.locals.frame data line 0 8
  have b1 := fieldRead h.locals.frame data line 8 8
  have b2 := fieldRead h.locals.frame data line 16 8
  rw [show r 10 + word 0 = r 10 from BitVec.add_zero _] at b0
  rv_window text ex
  simp only [h.stack, a0]
  exact ⟨h.get (by decide), b0.1, b1.1, b2.1, _, .refl,
    h.goto ⟨by dsimp only; decide, h.stack, h.thread⟩ rfl, by change _ + _ = _; decide, rfl,
    b0.2, b1.2, b2.2,
    rfl, rfl, rfl⟩

/-- The function saves the error and the parity. -/
theorem commitSave (code : Linked p I start (commit, btcdRV64VerifyTaprootLeafCommitment))
    (h : InCommit p H sp g depth I start first (commit + 112) (commitFields link r) cost s) :
    CheckedArrives p s fun u =>
      InCommit p H sp g depth I start first (commit + 130)
        (keyedFields link r (s.regs 11) (s.regs 12) (s.regs 10 &&& 0xff)) cost u ∧
        u.regs 8 = sp + word 8 ∧ u.regs 7 = sp + word 128 ∧ u.regs 6 = sp + word 8 + 32 ∧
        u.regs 11 = s.regs 11 ∧ u.regs 12 = s.regs 12 ∧
        ShaReply.argument u.mem (sp + word 8) 32 = ShaReply.argument s.mem (sp + word 8) 32 := by
  have h := h.known 8 (by decide)
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [h.stack]
  refine put h.locals code 160 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  rv_window text ex
  simp only [h.stack]
  refine put seat code 127 1 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun q => Taproot.read_low q _ _) fun m1 seat text => ?_
  rv_window text ex
  simp only [h.stack]
  refine put seat code 168 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  rv_until text ex 130
  simp only [h.stack]
  refine ⟨_, .refl, ⟨rfl, h.stack, h.thread, seat.forget fun q mem => ?_⟩, rfl, rfl, ?_, rfl, rfl,
    argument_words fun i hi => quad_words (fun f mem => seat.holds f ?_) i hi⟩
  · simp only [keyedFields, commitFields, List.mem_cons, List.mem_append] at mem ⊢
    tauto
  · rfl
  · simp only [quad, List.mem_cons, List.mem_append] at mem ⊢
    tauto

/-- The function moves the key to a second place. -/
theorem commitMove (code : Linked p I start (commit, btcdRV64VerifyTaprootLeafCommitment))
    (h : InCommit p H sp g depth I start first (commit + 130 + 72) l cost s) :
    CheckedArrives p s fun u =>
      InCommit p H sp g depth I start first (commit + 212) l cost u ∧ u.regs 8 = sp + word 128 ∧
        u.regs 7 = sp + word 95 ∧ u.regs 6 = sp + word 128 + 32 ∧ u.mem = s.mem ∧
        ∀ k, 10 ≤ k → k ≤ 15 → u.regs k = s.regs k := by
  refine from_pc (h.pc.trans (by decide : commit + 130 + 72 = commit + 202)) ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_until text ex 212
  refine ⟨_, .refl, h.goto ⟨rfl, h.stack, h.thread⟩ rfl, congrArg (· + _) h.stack,
    congrArg (· + _) h.stack, ?_, rfl, fun k low high => ?_⟩
  · exact congrArg (· + _) h.stack
  interval_cases k <;> rfl

/-- The type word of the two tweak errors is the one of errors.New. -/
theorem error_tag {t : Word × Array (BitVec 8)} (constant : Constant p I start t)
    (f : GoFrame p H ⟨sp, depth, n⟩ g I start first)
    (one : t = (btcdRV64ErrTweakRangeBase, btcdRV64ErrTweakRange) ∨
      t = (btcdRV64ErrTweakInfinityBase, btcdRV64ErrTweakInfinity)) :
    (DataAccess p.readable t.1 8 ∧ readLE first t.1 8 = errorTag) ∧
      DataAccess p.readable (t.1 + 8) 8 := by
  have loaded := constant.now f
  rcases one with rfl | rfl <;>
  · refine ⟨⟨⟨by decide, by simpa using constant.1.field 0 8 (by decide)⟩, ?_⟩, by decide,
      constant.1.field 8 8 (by decide)⟩
    simpa using (Text.readText (by decide) loaded 0 8 (by decide)).trans (by decide +kernel)

/-- An error of another type is not the first tweak error. -/
theorem rangeSkip (code : Linked p I start (commit, btcdRV64VerifyTaprootLeafCommitment))
    (tag : Constant p I start (btcdRV64ErrTweakRangeBase, btcdRV64ErrTweakRange))
    (h : InCommit p H sp g depth I start first (commit + 212 + 72) l cost s)
    (other : s.regs 11 ≠ errorTag) :
    CheckedArrives p s fun u =>
      InCommit p H sp g depth I start first (commit + 330) l cost u ∧ u.mem = s.mem ∧
        ∀ k, 10 ≤ k → k ≤ 12 → u.regs k = s.regs k := by
  refine from_pc (h.pc.trans (by decide : commit + 212 + 72 = commit + 284)) ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  obtain ⟨get, same⟩ := (error_tag tag h.locals.frame (.inl rfl)).1
  rv_window text ex
  rw [show commit + 7893776#64 = btcdRV64ErrTweakRangeBase by decide, same]
  refine ⟨get, ?_⟩
  rw [ite_eq_left (by simpa using fun eq => other eq.symm)]
  refine ⟨_, .refl, h.goto ⟨rfl, h.stack, h.thread⟩ rfl, rfl, fun k low high => ?_⟩
  interval_cases k <;> rfl

/-- An error of another type is not the second tweak error. -/
theorem infinitySkip (code : Linked p I start (commit, btcdRV64VerifyTaprootLeafCommitment))
    (tag : Constant p I start (btcdRV64ErrTweakInfinityBase, btcdRV64ErrTweakInfinity))
    (h : InCommit p H sp g depth I start first (commit + 330) l cost s)
    (other : s.regs 11 ≠ errorTag) :
    CheckedArrives p s fun u =>
      InCommit p H sp g depth I start first (commit + 376) l cost u ∧ u.mem = s.mem ∧
        ∀ k, 10 ≤ k → k ≤ 12 → u.regs k = s.regs k := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  obtain ⟨get, same⟩ := (error_tag tag h.locals.frame (.inr rfl)).1
  rv_window text ex
  rw [show commit + 7893792#64 = btcdRV64ErrTweakInfinityBase by decide, same]
  refine ⟨get, ?_⟩
  rw [ite_eq_left (by simpa using fun eq => other eq.symm)]
  refine ⟨_, .refl, h.goto ⟨rfl, h.stack, h.thread⟩ rfl, rfl, fun k low high => ?_⟩
  interval_cases k <;> rfl

/-- An error of this type is compared with the first tweak error. -/
theorem rangeCall (code : Linked p I start (commit, btcdRV64VerifyTaprootLeafCommitment))
    (tag : Constant p I start (btcdRV64ErrTweakRangeBase, btcdRV64ErrTweakRange))
    (h : InCommit p H sp g depth I start first (commit + 212 + 72) l cost s)
    (one : s.regs 11 = errorTag) :
    CheckedArrives p s fun u =>
      InCommit p H sp g depth I start first btcdRV64InterfaceEqualTrampolineBase l cost u ∧
        u.regs 1 = commit + 314 ∧ u.regs 10 = errorTag := by
  refine from_pc (h.pc.trans (by decide : commit + 212 + 72 = commit + 284)) ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  obtain ⟨⟨get, same⟩, next⟩ := error_tag tag h.locals.frame (.inl rfl)
  rv_window text ex
  rw [show commit + 7893776#64 = btcdRV64ErrTweakRangeBase by decide, same]
  refine ⟨get, ?_⟩
  rw [ite_eq_right (by simpa using one.symm)]
  rv_window text ex
  rw [show commit + 7893784#64 = btcdRV64ErrTweakRangeBase + 8 by decide]
  exact ⟨next, _, .refl, h.goto ⟨by dsimp only; decide, h.stack, h.thread⟩ rfl,
    by change _ + _ = _; decide, one⟩

/-- An error of this type is compared with the second tweak error. -/
theorem infinityCall (code : Linked p I start (commit, btcdRV64VerifyTaprootLeafCommitment))
    (tag : Constant p I start (btcdRV64ErrTweakInfinityBase, btcdRV64ErrTweakInfinity))
    (h : InCommit p H sp g depth I start first (commit + 330) l cost s)
    (one : s.regs 11 = errorTag) :
    CheckedArrives p s fun u =>
      InCommit p H sp g depth I start first btcdRV64InterfaceEqualTrampolineBase l cost u ∧
        u.regs 1 = commit + 360 ∧ u.regs 10 = errorTag := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  obtain ⟨⟨get, same⟩, next⟩ := error_tag tag h.locals.frame (.inr rfl)
  rv_window text ex
  rw [show commit + 7893792#64 = btcdRV64ErrTweakInfinityBase by decide, same]
  refine ⟨get, ?_⟩
  rw [ite_eq_right (by simpa using one.symm)]
  rv_window text ex
  rw [show commit + 7893800#64 = btcdRV64ErrTweakInfinityBase + 8 by decide]
  exact ⟨next, _, .refl, h.goto ⟨by dsimp only; decide, h.stack, h.thread⟩ rfl,
    by change _ + _ = _; decide, one⟩

/-- The first tweak error gets its own message. Any other error stays. -/
theorem rangeReply (code : Linked p I start (commit, btcdRV64VerifyTaprootLeafCommitment))
    (h : InCommit p H sp g depth I start first (commit + 314) (keyedFields link r err data odd) cost
    s) :
    CheckedArrives p s fun u =>
      InCommit p H sp g depth I start first (commit + 620) (keyedFields link r err data odd) cost u
      ∨
        InCommit p H sp g depth I start first (commit + 330) (keyedFields link r err data odd) cost
          u ∧ u.regs 11 = err := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 160) 8 = err := h.know (160, 8, _) (by simp)
  rv_window text ex
  split
  · exact ⟨_, .refl, .inl (h.goto ⟨by dsimp only; decide, h.stack, h.thread⟩ rfl)⟩
  rv_until text ex 330
  simp only [h.stack, a0]
  exact ⟨h.get (by decide), h.get (by decide), h.get (by decide), _, .refl,
    .inr ⟨h.goto ⟨by dsimp only; decide, h.stack, h.thread⟩ rfl, rfl⟩⟩

/-- The second tweak error gets its own message. Any other error stays. -/
theorem infinityReply (code : Linked p I start (commit, btcdRV64VerifyTaprootLeafCommitment))
    (h : InCommit p H sp g depth I start first (commit + 360) (keyedFields link r err data odd) cost
    s) :
    CheckedArrives p s fun u =>
      InCommit p H sp g depth I start first (commit + 564) (keyedFields link r err data odd) cost u
      ∨
        InCommit p H sp g depth I start first (commit + 376) (keyedFields link r err data odd) cost
          u ∧ u.regs 11 = err := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 160) 8 = err := h.know (160, 8, _) (by simp)
  rv_window text ex
  split
  · exact ⟨_, .refl, .inl (h.goto ⟨by dsimp only; decide, h.stack, h.thread⟩ rfl)⟩
  rv_until text ex 376
  simp only [h.stack, a0]
  exact ⟨h.get (by decide), h.get (by decide), h.get (by decide), _, .refl,
    .inr ⟨h.goto ⟨by dsimp only; decide, h.stack, h.thread⟩ rfl, rfl⟩⟩

/-- The function returns any other error as it is. -/
theorem commitOther (code : Linked p I start (commit, btcdRV64VerifyTaprootLeafCommitment))
    (h : InCommit p H sp g depth I start first (commit + 376) l cost s) (error : s.regs 11 ≠ 0)
    (at_ : (0, 8, link) ∈ l) (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun u => u.pc = link ∧ u.regs 2 = sp + 200 ∧ u.regs 27 = g ∧
      u.regs 10 ≠ 0 ∧ u.mem = s.mem := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  obtain ⟨get, cell⟩ := h.linkGet at_ (by decide)
  rv_window text ex
  rw [ite_eq_left (by simpa using error)]
  rv_window text ex
  simp only [h.stack, cell]
  exact ⟨get, even, trivial, h.thread, error, trivial⟩

end BtcLean.Impl.ISA.RV64.Taproot
