import BtcLean.Impl.ISA.X86.SigCacheFetch

/-!
  # The end of Exists on x86-64

  Exists releases the lock and then compares the key and the signature of the
  entry with its arguments. It calls the comparison of the runtime only if the
  lengths agree.

  Checked claims:
  * Each block from the release of the lock on reaches the next call or the
    return.
-/

namespace BtcLean.Impl.ISA.X86.SigCache

open BtcLean.Impl.Btcd.RiscV (Word Memory readByte readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- A stored byte reads back as the low byte of the stored word. -/
theorem read_low_byte (w a : Word) (q : Memory) :
    readLE (Btcd.RiscV.storeLE 1 q a w) a 1 = (w.truncate 8).zeroExtend 64 := by
  rw [readByte, Btcd.RiscV.storeLE]
  simp only [BitVec.sub_self, BitVec.toNat_zero, Nat.zero_lt_one, ↓reduceIte, Nat.mul_zero]
  bv_decide

/-- The test of the low byte of a Go bool is a test of the byte. -/
theorem byte_test (x : Word) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 (BitVec.truncate 8 x))) ==
      0) = (x.truncate 8 == 0) := by
  bv_decide

namespace Exists

variable {p : Permissions} {H : GoHeap} {sp g sc : Word} {depth cost : Nat}
  {I : Word → Prop} {start first : Memory} {l : Fields} {s : State}

/-- After the addition a negative count means that a writer waits, and the
method wakes it. It keeps the result of the lookup in its frame meanwhile. -/
theorem released (h : Kept p H layout sp g depth I start first l cost s.mem)
    (code : Coded p I start) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 229) sp g s) (r0 : s.regs 0 = sc)
    (avoid : Avoid l [(31, 1)] layout.top) :
    CheckedArrives p s fun u =>
      Kept p H layout sp g depth I start first l cost u.mem ∧ Runs (here + 251) sp g u ∧
        u.regs 3 = s.regs 3 ∨
      ∃ m, Kept p H layout sp g depth I start first
          ((31, 1, (s.regs 3).truncate 8 |>.zeroExtend 64) :: l) cost m ∧
        Enters btcdAMD64ReadUnlockSlowBase (here + 246) sp g m u ∧ u.regs 0 = sc := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  split_ifs
  · refine ⟨by dsimp only; decide, _, .refl, .inl ⟨h, ⟨by dsimp only; decide,
      by simp [put, run.stack], by simp [put, run.thread], by simp [put, run.low],
      by simp [put, run.high]⟩, by simp [put]⟩⟩
  refine from_pc (a := here + 235) (by dsimp only; decide) ?_
  x86_block text
  simp only [zero_add_word, run.stack]
  refine Kept.put user h code 31 1 avoid (by decide) (read_low_byte _ _) fun q h text => ?_
  x86_block text
  simp only [run.stack]
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, .inr ⟨_, h,
    ⟨⟨by dsimp only; decide, by simp [put], by simp [put, run.thread], by simp [put, run.low],
      by simp [put, run.high]⟩, rfl⟩, by simp [put, r0]⟩⟩

/-- After the wake the method loads the result of the lookup again. -/
theorem woken {b : Word} (h : Kept p H layout sp g depth I start first l cost s.mem)
    (code : Coded p I start) (user : Canonical p) (run : Runs (here + 246) sp g s)
    (known : (31, 1, b) ∈ l) :
    CheckedArrives p s fun u =>
      Kept p H layout sp g depth I start first l cost u.mem ∧ Runs (here + 251) sp g u ∧
        u.regs 3 = b := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have value : readLE s.mem (sp + 31) 1 = b := h.holds (31, 1, b) known
  go_step text 251 run [value]
  exact ⟨h.get user 31 1 (by decide), by dsimp only; decide, _, .refl, h, ⟨by dsimp only; decide,
    by simp [put, run.stack], by simp [put, run.thread], by simp [put, run.low],
    by simp [put, run.high]⟩, by simp [put]⟩

/-- After the release a zero result of the lookup makes the method return
zero. Otherwise it compares the lengths of the keys, and if they agree it
calls the comparison of the bytes. -/
theorem keys {x : Nat → Word} {k kn : Word}
    (h : Kept p H layout sp g depth I start first l cost s.mem)
    (code : Coded p I start) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 251) sp g s) (sub : ∀ q ∈ six 32 x ++ [(208, 8, k), (216, 8, kn)], q ∈ l) :
    CheckedArrives p s fun u =>
      Kept p H layout sp g depth I start first l cost u.mem ∧ Runs (here + 348) sp g u ∧
        (u.regs 0).truncate 8 = 0 ∨
      (s.regs 3).truncate 8 ≠ 0 ∧
        (Kept p H layout sp g depth I start first l cost u.mem ∧ Runs (here + 295) sp g u ∧
          (u.regs 0).truncate 8 = 0 ∨
        x 4 = kn ∧ ∃ m, Kept p H layout sp g depth I start first l cost m ∧
          Enters btcdAMD64MemEqualBase (here + 295) sp g m u ∧ u.regs 0 = x 3 ∧ u.regs 3 = k ∧
          u.regs 1 = x 4) := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  simp only [byte_test]
  by_cases zero : (s.regs 3).truncate 8 = 0
  · simp only [zero, beq_self_eq_true, ↓reduceIte]
    refine from_pc (a := here + 346) (by dsimp only; decide) ?_
    x86_block text 348
    exact ⟨by dsimp only; decide, _, .refl, .inl ⟨h, ⟨by dsimp only; decide,
      by simp [put, run.stack], by simp [put, run.thread], by simp [put, run.low],
      by simp [put, run.high]⟩, by simp [put]⟩⟩
  simp only [beq_eq_false_iff_ne.mpr zero, Bool.false_eq_true, ↓reduceIte]
  refine from_pc (a := here + 255) (by dsimp only; decide) ?_
  have v64 : readLE s.mem (sp + 64) 8 = x 4 := h.holds (64, 8, x 4) (sub _ (by field_mem))
  have v216 : readLE s.mem (sp + 216) 8 = kn := h.holds (216, 8, kn) (sub _ (by field_mem))
  go_step text run [v64, v216]
  refine ⟨h.get user 64 8 (by decide), h.get user 216 8 (by decide), ?_⟩
  by_cases same : x 4 = kn
  · simp only [same, beq_self_eq_true, ↓reduceIte]
    refine from_pc (a := here + 277) (by dsimp only; decide) ?_
    have v56 : readLE s.mem (sp + 56) 8 = x 3 := h.holds (56, 8, x 3) (sub _ (by field_mem))
    have v208 : readLE s.mem (sp + 208) 8 = k := h.holds (208, 8, k) (sub _ (by field_mem))
    go_step text run [v56, v208]
    exact ⟨h.get user 56 8 (by decide), h.get user 208 8 (by decide), h.below user deep,
      by dsimp only; decide, _, .refl, .inr ⟨zero, .inr ⟨_, h, ⟨⟨by dsimp only; decide,
        by simp [put], by simp [put, run.thread], by simp [put, run.low], by simp [put, run.high]⟩,
        rfl⟩, by simp [put], by simp [put], by simp [put]⟩⟩⟩
  have differ : (kn == x 4) = false := beq_eq_false_iff_ne.mpr (Ne.symm same)
  simp only [differ, Bool.false_eq_true, ↓reduceIte]
  x86_block text 295
  exact ⟨by dsimp only; decide, _, .refl, .inr ⟨zero, .inl ⟨h, ⟨by dsimp only; decide,
    by simp [put, run.stack], by simp [put, run.thread], by simp [put, run.low],
    by simp [put, run.high]⟩, by simp [put]⟩⟩⟩

/-- After the comparison of the keys a zero result makes the method return
zero. Otherwise it compares the lengths of the signatures, and if they agree it
calls the comparison of the bytes. -/
theorem signatures {x : Nat → Word} {c cn : Word}
    (h : Kept p H layout sp g depth I start first l cost s.mem)
    (code : Coded p I start) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 295) sp g s) (sub : ∀ q ∈ six 32 x ++ [(184, 8, c), (192, 8, cn)], q ∈ l) :
    CheckedArrives p s fun u =>
      Kept p H layout sp g depth I start first l cost u.mem ∧ Runs (here + 348) sp g u ∧
        (u.regs 0).truncate 8 = 0 ∨
      (s.regs 0).truncate 8 ≠ 0 ∧ x 1 = cn ∧
        ∃ m, Kept p H layout sp g depth I start first l cost m ∧
        Enters btcdAMD64MemEqualBase (here + 340) sp g m u ∧ u.regs 0 = x 0 ∧ u.regs 3 = c ∧
        u.regs 1 = x 1 := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  simp only [byte_test]
  by_cases zero : (s.regs 0).truncate 8 = 0
  · simp only [zero, beq_self_eq_true, ↓reduceIte]
    refine from_pc (a := here + 342) (by dsimp only; decide) ?_
    x86_block text 348
    exact ⟨by dsimp only; decide, _, .refl, .inl ⟨h, ⟨by dsimp only; decide,
      by simp [put, run.stack], by simp [put, run.thread], by simp [put, run.low],
      by simp [put, run.high]⟩, by simp [put]⟩⟩
  simp only [beq_eq_false_iff_ne.mpr zero, Bool.false_eq_true, ↓reduceIte]
  refine from_pc (a := here + 299) (by dsimp only; decide) ?_
  have v40 : readLE s.mem (sp + 40) 8 = x 1 := h.holds (40, 8, x 1) (sub _ (by field_mem))
  have v192 : readLE s.mem (sp + 192) 8 = cn := h.holds (192, 8, cn) (sub _ (by field_mem))
  go_step text run [v40, v192]
  refine ⟨h.get user 40 8 (by decide), h.get user 192 8 (by decide), ?_⟩
  by_cases same : x 1 = cn
  · simp only [same, beq_self_eq_true, ↓reduceIte]
    refine from_pc (a := here + 322) (by dsimp only; decide) ?_
    have v32 : readLE s.mem (sp + 32) 8 = x 0 := h.holds (32, 8, x 0) (sub _ (by field_mem))
    have v184 : readLE s.mem (sp + 184) 8 = c := h.holds (184, 8, c) (sub _ (by field_mem))
    go_step text run [v32, v184]
    exact ⟨h.get user 32 8 (by decide), h.get user 184 8 (by decide), h.below user deep,
      by dsimp only; decide, _, .refl, .inr ⟨zero, _, h, ⟨⟨by dsimp only; decide,
        by simp [put], by simp [put, run.thread], by simp [put, run.low], by simp [put, run.high]⟩,
        rfl⟩, by simp [put], by simp [put], by simp [put]⟩⟩
  have differ : (cn == x 1) = false := beq_eq_false_iff_ne.mpr (Ne.symm same)
  simp only [differ, Bool.false_eq_true, ↓reduceIte]
  x86_block text 348
  exact ⟨by dsimp only; decide, _, .refl, .inl ⟨h, ⟨by dsimp only; decide,
    by simp [put, run.stack], by simp [put, run.thread], by simp [put, run.low],
    by simp [put, run.high]⟩, by simp [put]⟩⟩

/-- After the comparison of the signatures the method goes to its end. -/
theorem last (h : Kept p H layout sp g depth I start first l cost s.mem)
    (code : Coded p I start) (run : Runs (here + 340) sp g s) :
    CheckedArrives p s fun u => Runs (here + 348) sp g u ∧ u.regs 0 = s.regs 0 ∧
      u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text 348
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, run.stack, run.thread, run.low,
    run.high⟩, rfl, rfl⟩

/-- At its end the method returns to its caller with its result and the memory
unchanged. -/
theorem leave {link : Word} (h : Kept p H layout sp g depth I start first l cost s.mem)
    (code : Coded p I start) (user : Canonical p) (canonical : link.toNat < 2 ^ 47)
    (run : Runs (here + 348) sp g s) (known : (136, 8, link) ∈ l) :
    CheckedArrives p s fun u => Runs link (sp + word 144) g u ∧ u.regs 0 = s.regs 0 ∧
      u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have link' : readLE s.mem (sp + 136) 8 = link := h.holds (136, 8, link) known
  have up : sp - -128 = sp + 128 := by bv_decide
  have up8 : sp + 128 + 8 = sp + 136 := by bv_decide
  go_step text run [up, up8, link']
  exact ⟨h.get user 128 8 (by decide), h.get user 136 8 (by decide), canonical,
    ⟨rfl, by simp only [put]; rw [word]; bv_decide, by simp [put, run.thread],
      by simp [put, run.low],
      by simp [put, run.high]⟩⟩

end Exists

end BtcLean.Impl.ISA.X86.SigCache
