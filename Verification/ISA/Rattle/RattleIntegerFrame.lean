import RattleSignatureRight

/-!
  # Joining the integer checks to the layout and flag decisions

  The flag word and caller stack registers survive every data check.
  The second integer reuses the two lengths and the original pointer.
  Its memory accesses therefore refer to the same body as the header.

  Checked claims:
  * The accepted layout supplies both live machine lengths.
  * The integer checks preserve the caller's frame.
  * Their successful branches are equivalent to the two minimality tests.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072
set_option maxHeartbeats 1000000

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed)

variable {p : RV64.Permissions} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}

/-- The checker preserves the byte image and every register other
than its five argument and scratch registers. -/
def EncodingFrame (r : Nat → Word) (m : Memory) (fs : Word) (t : State) : Prop :=
  t.mem = m ∧ t.fsBase = fs ∧ ∀ i, i ≠ 1 → i ≠ 6 → i ≠ 8 → i ≠ 9 → i ≠ 10 → t.regs i = r i

variable {a b n k : Nat} {t u : State}

/-- Preserved memory and registers pass through consecutive checks. -/
theorem EncodingFrame.trans (first : EncodingFrame r m fs u)
    (last : EncodingFrame u.regs m fs t) : EncodingFrame r m fs t :=
  ⟨last.1, last.2.1, fun i h j k l v => (last.2.2 i h j k l v).trans (first.2.2 i h j k l v)⟩

/-- The input pointer remains available at every continuation. -/
theorem EncodingFrame.ptr (h : EncodingFrame r m fs t) : t.regs 3 = r 3 :=
  h.2.2 3 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The outer checks preserve the receiver flag word and stack. -/
theorem HeaderRead.frame (h : HeaderRead n r m fs k t) : EncodingFrame (withFlags m r) m fs t := by
  obtain ⟨_, _, header⟩ := h
  unfold SignaturePrefix at header
  split at header
  · obtain ⟨_, _, _, _, regs, thread, mem⟩ := header
    refine ⟨mem, thread, ?_⟩
    intro i _ six eight _ _
    rw [regs]
    split <;> simp only [put_apply, ite_eq_right eight, ite_eq_right six]
  · obtain ⟨_, _, regs, thread, mem⟩ := header
    exact ⟨mem, thread, by rw [regs]; intros; rfl⟩

/-- The length and integer-tag checks preserve the original memory,
input pointer, caller stack and loaded verification flags. -/
theorem LayoutResult.frame (h : LayoutResult n r m fs k t) :
    EncodingFrame (withFlags m r) m fs t := by
  obtain ⟨_, _, header, result⟩ := h
  split at result
  · obtain ⟨_, _, _, _, regs, thread, mem⟩ := result
    apply header.frame.trans
    refine ⟨mem, thread, ?_⟩
    intro i _ six eight nine _
    rw [regs]
    split <;> simp only [put_apply, ite_eq_right nine, ite_eq_right eight, ite_eq_right six]
  · obtain ⟨_, rfl⟩ := result
    exact header.frame

/-- Arriving at the first integer checks leaves both measured lengths
in their expected registers and preserves the whole body length. -/
theorem LayoutResult.lengths (h : LayoutResult n r m fs k t)
    (next : t.pc = btcdAMD64CheckSignatureEncodingBase + 179) :
    t.regs 1 = r 1 ∧ t.regs 6 = word (firstLength m r) ∧
      t.regs 8 = word (secondLength (firstLength m r) m r) := by
  obtain ⟨_, u, header, result⟩ := h
  split at result
  · rename_i ok
    obtain ⟨_, _, _, _, _, _, ptr, count, _⟩ := header.continue_at ok
    obtain ⟨_, _, inner⟩ := result
    have lower := (inner.continue_iff.1.mp next).1
    obtain ⟨_, _, regs, _⟩ := inner
    rw [ite_eq_right (not_le.mpr lower)] at regs
    rw [regs, ← count]
    simp only [firstLength, secondLength, ptr]
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, rfl⟩ := result
    obtain ⟨_, _, header⟩ := header
    unfold SignaturePrefix at header
    split at header
    · obtain ⟨_, _, _, pc, _⟩ := header
      rw [next] at pc
      split_ifs at pc <;> exact absurd pc (by decide)
    · have pc := header.2.1
      rw [next] at pc
      exact absurd pc (by decide)

/-- A layout failure cannot enter the later policy check. Only a
disabled encoding check can jump straight to the nil-error epilogue. -/
theorem LayoutResult.targets (h : LayoutResult n r m fs k t) :
    t.pc ≠ btcdAMD64CheckSignatureEncodingBase + 452 ∧
    (t.pc = btcdAMD64CheckSignatureEncodingBase + 1313 ↔ ¬checksHeader (withFlags m r 2)) := by
  obtain ⟨_, _, header, result⟩ := h
  split at result
  · rename_i next
    obtain ⟨gate, _⟩ := header.continue_at next
    obtain ⟨_, _, _, pc, _⟩ := result
    rw [pc]
    simp only [gate]
    split_ifs <;> decide
  · obtain ⟨_, rfl⟩ := result
    obtain ⟨_, _, header⟩ := header
    unfold SignaturePrefix at header
    split at header
    · rename_i gate
      obtain ⟨_, _, _, pc, _⟩ := header
      rw [pc]
      simp only [gate]
      split_ifs <;> decide
    · rename_i disabled
      rw [header.2.1]
      exact ⟨by decide, iff_of_true rfl disabled⟩

/-- The first integer changes at most register nine and the arithmetic
flags. Its three malformed outcomes cannot select either later success PC. -/
theorem LeftResult.observed (h : LeftResult a r m fs k t) :
    EncodingFrame r m fs t ∧ t.regs 1 = r 1 ∧ t.regs 6 = r 6 ∧ t.regs 8 = r 8 ∧
    t.pc ≠ btcdAMD64CheckSignatureEncodingBase + 452 ∧
    t.pc ≠ btcdAMD64CheckSignatureEncodingBase + 1313 ∧
    (t.pc = btcdAMD64CheckSignatureEncodingBase + 293 ↔
      MinimalInteger a (m (r 3 + 4)).toNat (m (r 3 + 5)).toNat) := by
  unfold LeftResult at h
  simp only [Ne, ite_not] at h
  split_ifs at h
  all_goals
    obtain ⟨_, pc, regs, mem, thread⟩ := h
    rw [pc]
    refine ⟨⟨mem, thread, ?_⟩, ?_, ?_, ?_, by decide, by decide, ?_⟩
  all_goals first
    | (intro i _ _ _ nine _; rw [regs] <;> simp only [put_apply, ite_eq_right nine])
    | (rw [regs] <;> rfl)
    | (simp_all [MinimalInteger, word])

/-- The second integer test preserves the caller's frame and reaches
the policy gate exactly when its tag and minimal encoding pass. -/
theorem RightResult.observed (h : RightResult a b r m fs k t) :
    EncodingFrame r m fs t ∧ t.pc ≠ btcdAMD64CheckSignatureEncodingBase + 1313 ∧
    (t.pc = btcdAMD64CheckSignatureEncodingBase + 452 ↔
      (m (r 3 + word (a + 4))).toNat = 2 ∧
      MinimalInteger b (m (r 3 + word (a + 6))).toNat (m (r 3 + word (a + 7))).toNat) := by
  unfold RightResult at h
  simp only [Ne, ite_not] at h
  split_ifs at h
  all_goals
    obtain ⟨_, pc, regs, mem, thread⟩ := h
    rw [pc]
    refine ⟨⟨mem, thread, ?_⟩, by decide, ?_⟩
  all_goals first
    | (intro i one _ _ nine ten; rw [regs]
       simp only [put_apply, ite_eq_right one, ite_eq_right nine, ite_eq_right ten])
    | (simp_all [MinimalInteger, word])

/-- The fifteen distinct error-construction sites in the linked function. -/
def encodingErrorPC (pc : Word) : Bool :=
  [1249, 1185, 1121, 1058, 995, 932, 869, 806, 743, 680, 230, 617, 554, 491, 389].any
    fun off => pc == btcdAMD64CheckSignatureEncodingBase + word off

/-- No encoding error starts at either nil-error epilogue. -/
theorem encoding_error_sites :
    encodingErrorPC (btcdAMD64CheckSignatureEncodingBase + 1313) = false ∧
    encodingErrorPC (btcdAMD64CheckSignatureEncodingBase + 1323) = false := by
  decide +kernel

/-- Stopping at an outer or length branch selects an encoding error
or the disabled nil-error epilogue. -/
theorem LayoutResult.sites (h : LayoutResult n r m fs k t)
    (stop : t.pc ≠ btcdAMD64CheckSignatureEncodingBase + 179) :
    t.pc = btcdAMD64CheckSignatureEncodingBase + 1313 ∨ encodingErrorPC t.pc := by
  obtain ⟨_, _, header, result⟩ := h
  split at result
  · obtain ⟨_, _, _, pc, _⟩ := result
    rw [pc] at stop ⊢
    split_ifs at * <;> first | exact (stop rfl).elim | decide
  · rename_i bad
    obtain ⟨_, rfl⟩ := result
    obtain ⟨_, _, header⟩ := header
    unfold SignaturePrefix at header
    split at header
    · obtain ⟨_, _, _, pc, _⟩ := header
      rw [pc] at bad ⊢
      split_ifs at * <;> first | exact (bad rfl).elim | decide
    exact .inl header.2.1

/-- A failed first integer check selects one of three encoding errors. -/
theorem LeftResult.sites (h : LeftResult a r m fs k t)
    (stop : t.pc ≠ btcdAMD64CheckSignatureEncodingBase + 293) : encodingErrorPC t.pc := by
  unfold LeftResult at h
  simp only [Ne, ite_not] at h
  split_ifs at h
  all_goals
    rw [h.2.1] at stop ⊢
    first | exact (stop rfl).elim | decide

/-- A completed second integer check selects the policy gate or an error. -/
theorem RightResult.sites (h : RightResult a b r m fs k t) :
    t.pc = btcdAMD64CheckSignatureEncodingBase + 452 ∨ encodingErrorPC t.pc := by
  unfold RightResult at h
  simp only [Ne, ite_not] at h
  split_ifs at h
  all_goals
    rw [h.2.1]
    decide

#assert_axioms encoding_error_sites
#assert_axioms LayoutResult.sites
#assert_axioms LeftResult.sites
#assert_axioms RightResult.sites
#assert_axioms EncodingFrame.trans
#assert_axioms LayoutResult.frame
#assert_axioms LayoutResult.lengths
#assert_axioms LayoutResult.targets
#assert_axioms LeftResult.observed
#assert_axioms RightResult.observed

end BtcLean.Impl.ISA.X86.Rattle
