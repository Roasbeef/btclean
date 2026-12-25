import BtcLean.Impl.ISA.X86.LeafHash

/-!
  # The blocks of btcd's leaf commitment check on x86-64

  verifyTaprootLeafCommitmentFields computes the Merkle root, tweaks the
  internal key by it and compares the result with the witness program and with
  the parity in the control block. This module covers the code up to the
  comparisons.

  Checked claims:
  * Each block between two calls sets the argument registers of the next call.
  * If there is no output key, then every path returns an error.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The parts of the stack that the function may change. -/
def commitArea : List (Nat × Nat) := [(0, 208), (208, 56)]

/-- The linked address of the function. -/
abbrev commit : Word := btcdAMD64VerifyTaprootLeafCommitmentBase

/-- The words that the function saves: its link and the arguments. -/
abbrev commitFields (link : Word) (r : Nat → Word) : Fields :=
  [(216, 8, r 3), (224, 8, r 1), (208, 8, r 0), (240, 8, r 6), (200, 8, link)]

/-- The words that the function saves after the call of TaprootOutputKey: the
two words of the error and the parity. -/
abbrev keyedFields (link : Word) (r : Nat → Word) (err data odd : Word) : Fields :=
  (160, 8, data) :: (119, 1, odd) :: (152, 8, err) :: commitFields link r

/-- The known words before the comparison: the computed key and the saved
words. -/
abbrev readyFields (link : Word) (r w : Nat → Word) (err data odd : Word) : Fields :=
  quad 87 w ++ keyedFields link r err data odd

/-- The first word of an error that errors.New made. -/
abbrev errorTag : Word := 0xafc4a0

/-- The state of the function in its frame. -/
abbrev InCommit := ReadyIn 264 commitArea

variable {p : Permissions} {H : GoHeap} {S sp g link src err data odd : Word} {D depth cost n : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {l : Fields} {r : Nat → Word}

/-- A field of the parsed control block has its first value. -/
theorem fieldRead (user : Canonical p) (f : GoFrame p H ⟨sp, depth, n⟩ g I start first)
    (data : Span (fun x => p.readable x ∧ I x) src 56) (k size : Nat)
    (fits : k + size ≤ 56 := by decide) :
    UserSpan p.readable (src + word k) size ∧
      readLE first (src + word k) size = readLE start (src + word k) size :=
  have part := data.field k size fits
  ⟨user.read (part.mono fun _ h => h.1), f.read (part.mono fun _ h => h.2)⟩

/-- The prologue saves the arguments and passes the leaf version, the path and
the script to the Merkle root. -/
theorem commitEnter (user : Canonical p)
    (code : Linked p I start (commit, btcdAMD64VerifyTaprootLeafCommitment))
    (h : GoLocals writerAssert p H ⟨S, D, 56⟩ g I start start [(0, 56)] [] 0 s.mem)
    (data : Span (fun x => p.readable x ∧ I x) (s.regs 0) 56) (deep : 216 ≤ D)
    (call : Calls commit link S g s) :
    CheckedArrives p s fun u =>
      InCommit p H (S - word 208) g (D - 208) I start start
        (Calls btcdAMD64TapscriptRootHashBase (commit + 81) (S - word 208) g)
        (commitFields link s.regs) 0 u ∧
        (u.regs 0).truncate 8 = (readLE start (s.regs 0 + word 25) 1).truncate 8 ∧
        u.regs 3 = readLE start (s.regs 0 + word 32) 8 ∧
        u.regs 1 = readLE start (s.regs 0 + word 40) 8 ∧
        u.regs 7 = readLE start (s.regs 0 + word 48) 8 ∧
        u.regs 6 = s.regs 6 ∧ u.regs 8 = s.regs 8 ∧ u.regs 9 = s.regs 9 := by
  have run := call.run
  refine from_pc run.pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have less : (S - 8 + -72).toNat = S.toNat - 80 := by
    rw [show S - 8 + -72 = S - word 80 by simp only [word]; bv_decide]
    exact StackArea.below_nat (by omega)
  have bp : S - 8 - 8 = S - word 208 + word 192 := by simp only [word]; bv_decide
  have base : S - word 208 + word 192 - 192 = S - word 208 := by simp only [word]; bv_decide
  have low : GoLocals writerAssert p H ⟨S - word 208, D - 208, 264⟩ g I start start commitArea
      [(200, 8, link)] 0 s.mem := opened call h 208 (by omega) rfl
  x86_block text
  simp only [zeroAdd, run.stack, run.thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨user.read guard.2.1, ?_⟩
  erw [ite_eq_right (Execute.above (by rw [less]; omega))]
  x86_block text
  simp only [run.stack, bp]
  refine put user low code 192 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  have seat := seat.forget (l' := [(200, 8, link)]) fun _ => .tail _
  x86_block text
  simp only [zeroAdd, base]
  refine put user seat code 240 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  x86_block text
  simp only [zeroAdd]
  refine put user seat code 208 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_
  x86_block text
  simp only [zeroAdd]
  refine put user seat code 224 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m4 seat text => ?_
  x86_block text
  simp only [zeroAdd]
  refine put user seat code 216 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m5 seat text => ?_
  have a0 := fieldRead user seat.frame data 25 1
  have a1 := fieldRead user seat.frame data 32 8
  have a2 := fieldRead user seat.frame data 40 8
  have a3 := fieldRead user seat.frame data 48 8
  x86_block text
  simp only [zeroAdd]
  refine ⟨a0.1, a1.1, a2.1, a3.1, below user seat.frame (by omega), by dsimp only; decide, _,
    .refl, .asked seat (by omega) (enters% run) (by decide), ?_, a1.2, a2.2, a3.2, rfl, rfl, rfl⟩
  rw [← a0.2]
  dsimp only [X86.put]
  generalize readLE m5 _ 1 = x
  bv_decide

/-- The function tweaks the internal key by the root. -/
theorem commitKey (user : Canonical p)
    (code : Linked p I start (commit, btcdAMD64VerifyTaprootLeafCommitment))
    (h : InCommit p H sp g depth I start first (Runs (commit + 81) sp g) (commitFields link r) cost
      s) (deep : 8 ≤ depth) (data : Span (fun x => p.readable x ∧ I x) (r 0) 56) :
    CheckedArrives p s fun u =>
      InCommit p H sp g depth I start first
        (Calls btcdAMD64TaprootOutputKeyBase (commit + 123) sp g)
        (commitFields link r) cost u ∧ u.regs 0 = readLE start (r 0) 8 ∧
        u.regs 3 = readLE start (r 0 + word 8) 8 ∧ u.regs 1 = readLE start (r 0 + word 16) 8 ∧
        u.regs 7 = s.regs 0 ∧ u.regs 6 = s.regs 3 ∧ u.regs 8 = s.regs 1 := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 208) 8 = r 0 := h.know (208, 8, _) (by field_mem)
  have b0 := fieldRead user h.locals.frame data 0 8
  have b1 := fieldRead user h.locals.frame data 8 8
  have b2 := fieldRead user h.locals.frame data 16 8
  rw [show r 0 + word 0 = r 0 from BitVec.add_zero _] at b0
  x86_block text
  simp only [zeroAdd, addZero, run.stack, a0]
  exact ⟨h.get user (by decide), b0.1, b1.1, b2.1, below user h.locals.frame deep,
    by dsimp only; decide, _, .refl, .asked h.locals deep (enters% run) (by decide), b0.2, b1.2,
    b2.2, rfl, rfl, rfl⟩

/-- The function saves the error and the parity, and copies the key away. -/
theorem commitSave (user : Canonical p)
    (code : Linked p I start (commit, btcdAMD64VerifyTaprootLeafCommitment))
    (h : InCommit p H sp g depth I start first (Runs (commit + 123) sp g) (commitFields link r)
      cost s) :
    CheckedArrives p s fun u =>
      InCommit p H sp g depth I start first (Runs (commit + 192) sp g)
        (readyFields link r (words s.mem (sp + word 0)) (s.regs 3) (s.regs 1) (s.regs 0 &&& 0xff))
        cost u ∧ u.regs 3 = s.regs 3 ∧ u.regs 11 = sp + word 87 := by
  have run := h.run
  refine from_pc run.pc ?_
  have seat : GoLocals writerAssert p H ⟨sp, depth, 264⟩ g I start first commitArea
      (quad 0 (words s.mem (sp + word 0)) ++ commitFields link r) cost s.mem :=
    h.locals.known 0 (by dsimp only; decide)
  generalize words s.mem (sp + word 0) = w at seat ⊢
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put user seat code 152 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put user seat code 119 1 (of_decide_eq_true rfl) (by decide)
    (fun q => read_low q _ _) fun m1 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put user seat code 160 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  have c0 : readLE m2 sp 8 = w 0 := by simpa [word] using seat.holds (0, 8, _) (by field_mem)
  have c1 : readLE m2 (sp + 8) 8 = w 1 := seat.holds (8, 8, _) (by field_mem)
  vec_move run user seat text code c0 c1 0 120 m3
  have c2 : readLE m3 (sp + 16) 8 = w 2 := seat.holds (16, 8, _) (by field_mem)
  have c3 : readLE m3 (sp + (16 + 8)) 8 = w 3 := seat.holds (24, 8, _) (by field_mem)
  vec_move run user seat text code c2 c3 16 136 m4
  have c0 : readLE m4 (sp + 120) 8 = w 0 := seat.holds (120, 8, _) (by field_mem)
  have c1 : readLE m4 (sp + (120 + 8)) 8 = w 1 := seat.holds (128, 8, _) (by field_mem)
  vec_move run user seat text code c0 c1 120 87 m5
  have c2 : readLE m5 (sp + (120 + 16)) 8 = w 2 := seat.holds (136, 8, _) (by field_mem)
  have c3 : readLE m5 (sp + (120 + (16 + 8))) 8 = w 3 := seat.holds (144, 8, _) (by field_mem)
  vec_move run user seat text code c2 c3 136 103 m6
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, seat.forget (by
      intro q mem
      simp only [readyFields, keyedFields, commitFields, quad, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      tauto)⟩, rfl, rfl⟩

/-- The type word of the two tweak errors is the one of errors.New. -/
theorem error_tag (user : Canonical p) {t : Word × Array (BitVec 8)}
    (constant : Constant p I start t)
    (f : GoFrame p H ⟨sp, depth, n⟩ g I start first)
    (one : t = (btcdAMD64ErrTweakRangeBase, btcdAMD64ErrTweakRange) ∨
      t = (btcdAMD64ErrTweakInfinityBase, btcdAMD64ErrTweakInfinity)) :
    (UserSpan p.readable t.1 8 ∧ readLE first t.1 8 = errorTag) ∧
      UserSpan p.readable (t.1 + 8) 8 := by
  have loaded := constant.now f
  rcases one with rfl | rfl <;>
  · refine ⟨⟨user.read (by simpa using constant.1.field 0 8 (by decide)), ?_⟩,
      user.read (constant.1.field 8 8 (by decide))⟩
    simpa using (BtcLean.Impl.Btcd.RiscV.Text.readText (by decide) loaded 0 8 (by decide)).trans
      (by decide +kernel)

/-- An error of another type is not the first tweak error. -/
theorem rangeSkip (user : Canonical p)
    (code : Linked p I start (commit, btcdAMD64VerifyTaprootLeafCommitment))
    (tag : Constant p I start (btcdAMD64ErrTweakRangeBase, btcdAMD64ErrTweakRange))
    (h : InCommit p H sp g depth I start first (Runs (commit + 192) sp g) l cost s)
    (other : s.regs 3 ≠ errorTag) :
    CheckedArrives p s fun u =>
      InCommit p H sp g depth I start first (Runs (commit + 261) sp g) l cost u ∧ u.mem = s.mem ∧
        u.regs 3 = s.regs 3 ∧ u.regs 11 = s.regs 11 := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  obtain ⟨get, same⟩ := (error_tag user tag h.locals.frame (.inl rfl)).1
  dsimp only at get same
  x86_block text
  rw [show commit + (192#64 + (7#64 + 8363785)) = btcdAMD64ErrTweakRangeBase by decide, same]
  refine ⟨get, ?_⟩
  rw [ite_eq_left (by simpa using fun eq => other eq.symm)]
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, h.locals⟩, rfl, rfl, rfl⟩

/-- An error of another type is not the second tweak error. -/
theorem infinitySkip (user : Canonical p)
    (code : Linked p I start (commit, btcdAMD64VerifyTaprootLeafCommitment))
    (tag : Constant p I start (btcdAMD64ErrTweakInfinityBase, btcdAMD64ErrTweakInfinity))
    (h : InCommit p H sp g depth I start first (Runs (commit + 261) sp g) l cost s)
    (other : s.regs 3 ≠ errorTag) :
    CheckedArrives p s fun u =>
      InCommit p H sp g depth I start first (Runs (commit + 330) sp g) l cost u ∧ u.mem = s.mem ∧
        u.regs 3 = s.regs 3 ∧ u.regs 11 = s.regs 11 := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  obtain ⟨get, same⟩ := (error_tag user tag h.locals.frame (.inr rfl)).1
  dsimp only at get same
  x86_block text
  rw [show commit + (261#64 + (7#64 + 8363732)) = btcdAMD64ErrTweakInfinityBase by decide, same]
  refine ⟨get, ?_⟩
  rw [ite_eq_left (by simpa using fun eq => other eq.symm)]
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, h.locals⟩, rfl, rfl, rfl⟩

/-- An error of this type is compared with the first tweak error. -/
theorem rangeCall (user : Canonical p)
    (code : Linked p I start (commit, btcdAMD64VerifyTaprootLeafCommitment))
    (tag : Constant p I start (btcdAMD64ErrTweakRangeBase, btcdAMD64ErrTweakRange))
    (h : InCommit p H sp g depth I start first (Runs (commit + 192) sp g) l cost s)
    (deep : 8 ≤ depth) (one : s.regs 3 = errorTag) :
    CheckedArrives p s fun u =>
      InCommit p H sp g depth I start first
        (Calls btcdAMD64InterfaceEqualBase (commit + 222) sp g) l cost u ∧
        u.regs 0 = errorTag := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  obtain ⟨⟨get, same⟩, next⟩ := error_tag user tag h.locals.frame (.inl rfl)
  dsimp only at get same next
  x86_block text
  rw [show commit + (192#64 + (7#64 + 8363785)) = btcdAMD64ErrTweakRangeBase by decide, same]
  refine ⟨get, ?_⟩
  rw [ite_eq_right (by simpa using one.symm)]
  x86_block text
  simp only [run.stack]
  rw [show commit + (201#64 + (7#64 + 8363784)) = btcdAMD64ErrTweakRangeBase + 8 by decide]
  exact ⟨next, below user h.locals.frame deep, by dsimp only; decide, _, .refl,
    .asked h.locals deep (enters% run) (by decide), one⟩

/-- An error of this type is compared with the second tweak error. -/
theorem infinityCall (user : Canonical p)
    (code : Linked p I start (commit, btcdAMD64VerifyTaprootLeafCommitment))
    (tag : Constant p I start (btcdAMD64ErrTweakInfinityBase, btcdAMD64ErrTweakInfinity))
    (h : InCommit p H sp g depth I start first (Runs (commit + 261) sp g) l cost s)
    (deep : 8 ≤ depth) (one : s.regs 3 = errorTag) :
    CheckedArrives p s fun u =>
      InCommit p H sp g depth I start first
        (Calls btcdAMD64InterfaceEqualBase (commit + 293) sp g) l cost u ∧
        u.regs 0 = errorTag := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  obtain ⟨⟨get, same⟩, next⟩ := error_tag user tag h.locals.frame (.inr rfl)
  dsimp only at get same next
  x86_block text
  rw [show commit + (261#64 + (7#64 + 8363732)) = btcdAMD64ErrTweakInfinityBase by decide, same]
  refine ⟨get, ?_⟩
  rw [ite_eq_right (by simpa using one.symm)]
  x86_block text
  simp only [run.stack]
  rw [show commit + (270#64 + (7#64 + 8363731)) = btcdAMD64ErrTweakInfinityBase + 8 by decide]
  exact ⟨next, below user h.locals.frame deep, by dsimp only; decide, _, .refl,
    .asked h.locals deep (enters% run) (by decide), one⟩

/-- The first tweak error gets its own message. Any other error stays. -/
theorem rangeReply (user : Canonical p)
    (code : Linked p I start (commit, btcdAMD64VerifyTaprootLeafCommitment))
    (h : InCommit p H sp g depth I start first (Runs (commit + 222) sp g)
      (keyedFields link r err data odd) cost s) :
    CheckedArrives p s fun u =>
      InCommit p H sp g depth I start first (Runs (commit + 671) sp g)
        (keyedFields link r err data odd) cost u ∨
        InCommit p H sp g depth I start first (Runs (commit + 261) sp g)
          (keyedFields link r err data odd) cost u ∧ u.regs 3 = err := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 152) 8 = err := h.know (152, 8, _) (by field_mem)
  x86_block text
  split
  · exact ⟨by dsimp only; decide, _, .refl, .inl
      ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, h.locals⟩⟩
  x86_block text 261
  simp only [zeroAdd, run.stack, a0]
  exact ⟨h.get user (by decide), h.get user (by decide), h.get user (by decide),
    by dsimp only; decide, _, .refl, .inr
      ⟨⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, h.locals⟩, rfl⟩⟩

/-- The second tweak error gets its own message. Any other error stays. -/
theorem infinityReply (user : Canonical p)
    (code : Linked p I start (commit, btcdAMD64VerifyTaprootLeafCommitment))
    (h : InCommit p H sp g depth I start first (Runs (commit + 293) sp g)
      (keyedFields link r err data odd) cost s) :
    CheckedArrives p s fun u =>
      InCommit p H sp g depth I start first (Runs (commit + 593) sp g)
        (keyedFields link r err data odd) cost u ∨
        InCommit p H sp g depth I start first (Runs (commit + 330) sp g)
          (keyedFields link r err data odd) cost u ∧ u.regs 3 = err := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 152) 8 = err := h.know (152, 8, _) (by field_mem)
  x86_block text
  split
  · exact ⟨by dsimp only; decide, _, .refl, .inl
      ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, h.locals⟩⟩
  x86_block text 330
  simp only [zeroAdd, run.stack, a0]
  exact ⟨h.get user (by decide), h.get user (by decide), h.get user (by decide),
    by dsimp only; decide, _, .refl, .inr
      ⟨⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, h.locals⟩, rfl⟩⟩

/-- The function returns any other error as it is. -/
theorem commitOther (user : Canonical p)
    (code : Linked p I start (commit, btcdAMD64VerifyTaprootLeafCommitment))
    (h : InCommit p H sp g depth I start first (Runs (commit + 330) sp g) l cost s)
    (error : s.regs 3 ≠ 0) (at_ : (200, 8, link) ∈ l) (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun u => Runs link (sp + word 208) g u ∧ u.regs 0 ≠ 0 ∧ u.mem = s.mem := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have back : readLE s.mem (sp + 200) 8 = link := h.know (200, 8, _) at_
  have g0 := h.get user (q := 192) (k := 8) (by decide)
  have g1 := h.get user (q := 200) (k := 8) (by decide)
  x86_block text
  rw [ite_eq_left (by simpa using error)]
  x86_block text
  simp only [run.stack]
  exact ⟨g0, g1, (congrArg BitVec.toNat back).trans_lt canonical,
    ⟨back, rfl, run.thread, run.low, run.high⟩, error⟩

end BtcLean.Impl.ISA.X86.Taproot
