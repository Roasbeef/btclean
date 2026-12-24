import BtcLean.Impl.ISA.RV64.CoreDeleteMatch

/-!
  # The byte comparison of FindAndDelete on RV64

  Checked claims:
  * The loop finds out whether all bytes are equal.
  * A full match moves the iterator and raises the count by one.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open X86 (Counts.low Counts.value Counts.signed Counts.add Counts.same Counts.distance)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {g r : Nat → Word}
  {sp script pattern last cur pdata z : Word} {pcap size rem found : Nat}

/-- One pair of bytes is compared. -/
private theorem matchStep {i : Nat} (linked : Linked p m) (lt : i < size)
    (small : size < 2 ^ 31) (r15 : r 15 = pdata + word i) (r11 : r 11 = pdata + word size)
    (r14 : r 14 = cur + word i) (readp : Span p.readable pdata size)
    (readc : Span p.readable cur size) :
    CheckedArrives p ⟨delete + 270, r, m⟩ (fun t => t.mem = m ∧
      (∀ j ∈ [2, 3, 4, 6, 8, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29, 10], t.regs j = r j) ∧
      (m (pdata + word i) ≠ m (cur + word i) ∧ t.pc = delete + 282 ∨
        m (pdata + word i) = m (cur + word i) ∧
          t.pc = (if i + 1 = size then delete + 370 else delete + 270) ∧
          t.regs 15 = pdata + word (i + 1) ∧ t.regs 11 = pdata + word size ∧
          t.regs 14 = cur + word (i + 1))) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  have a1 : DataAccess p.readable (pdata + word i) 1 :=
    ⟨Nat.mod_one _, by simpa using readp.field i 1 (by omega)⟩
  have a2 : DataAccess p.readable (cur + word i) 1 :=
    ⟨Nat.mod_one _, by simpa using readc.field i 1 (by omega)⟩
  rv_steps 1 linked ex linked [r15, r11, r14]
  have same : (readLE m (pdata + word i) 1 == readLE m (cur + word i) 1) =
      decide (m (pdata + word i) = m (cur + word i)) := by
    rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte]
    generalize m (pdata + word i) = x
    generalize m (cur + word i) = y
    bv_decide
  rw [same]
  by_cases eq : m (pdata + word i) = m (cur + word i)
  · have next : word i + 1#64 = word (i + 1) := Counts.add i 1
    simp only [eq, decide_true, ↓reduceIte]
    rv_steps 1 linked ex linked [r15, r11, r14, next,
      same_place pdata (i := size) (j := i + 1) (by omega) (by omega)] 270
    refine ⟨_, .refl, rfl, by simp [put_apply], .inr ⟨?_, ?_, ?_, ?_⟩⟩
    · by_cases h : i + 1 = size
      · simp [h]
      · simp [h, Ne.symm h]
    all_goals simp [put_apply, r11]
  · simp only [eq, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, .refl, rfl, by simp [put_apply], .inl ⟨eq, rfl⟩⟩

/-- The whole comparison of one candidate. -/
theorem matchBytes (linked : Linked p m) (some : 0 < size) (small : size < 2 ^ 31)
    (r15 : r 15 = pdata) (r11 : r 11 = pdata + word size) (r14 : r 14 = cur)
    (readp : Span p.readable pdata size) (readc : Span p.readable cur size) :
    CheckedArrives p ⟨delete + 270, r, m⟩ (fun t => t.mem = m ∧
      (∀ j ∈ [2, 3, 4, 6, 8, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29, 10], t.regs j = r j) ∧
      ((∀ i < size, m (pdata + word i) = m (cur + word i)) ∧ t.pc = delete + 370 ∨
        ¬(∀ i < size, m (pdata + word i) = m (cur + word i)) ∧ t.pc = delete + 282)) := by
  suffices ∀ d i, i + d = size → 0 < d → ∀ r, r 15 = pdata + word i →
      r 11 = pdata + word size → r 14 = cur + word i →
      (∀ j < i, m (pdata + word j) = m (cur + word j)) →
      CheckedArrives p ⟨delete + 270, r, m⟩ (fun t => t.mem = m ∧
        (∀ j ∈ [2, 3, 4, 6, 8, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29, 10],
          t.regs j = r j) ∧
        ((∀ i < size, m (pdata + word i) = m (cur + word i)) ∧ t.pc = delete + 370 ∨
          ¬(∀ i < size, m (pdata + word i) = m (cur + word i)) ∧ t.pc = delete + 282)) from
    this size 0 (by omega) some r (by simp [r15, word]) r11 (by simp [r14, word]) (by simp)
  intro d
  induction d with
  | zero => omega
  | succ d ih =>
    intro i total _ r r15 r11 r14 before
    obtain ⟨t, path, mem, kept, ⟨bad, pc⟩ | ⟨good, pc, r15, r11, r14⟩⟩ :=
      matchStep linked (by omega) small r15 r11 r14 readp readc
    · exact ⟨t, path, mem, kept, .inr ⟨fun all => bad (all i (by omega)), pc⟩⟩
    have before (j) (lt : j < i + 1) : m (pdata + word j) = m (cur + word j) := by
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
      · exact before j lt
      · exact good
    by_cases done : i + 1 = size
    · rw [ite_eq_left done] at pc
      exact ⟨t, path, mem, kept, .inl ⟨done ▸ before, pc⟩⟩
    · rw [ite_eq_right done] at pc
      obtain ⟨pc2, r2, m2⟩ := t
      dsimp only at *
      subst pc mem
      obtain ⟨t, path2, mem, kept2, post⟩ := ih (i + 1) (by omega) (by omega) r2 r15 r11 r14 before
      exact ⟨t, path.trans path2, mem, fun j mem => (kept2 j mem).trans (kept j mem), post⟩

/-- The iterator moves behind a full match. -/
theorem seekAdvance {rest : Nat} (linked : Linked p m) (room : Room p 4096 224 0 sp)
    (seek : DeleteSeek g r sp script pattern last cur pdata z pcap size rem found)
    (length : r 10 = word size) (split : rem = size + rest) (stop : last = cur + word rem)
    (small : rem < 2 ^ 31) (few : found + 1 < 2 ^ 31) (short : size < 2 ^ 30) :
    CheckedArrives p ⟨delete + 370, r, m⟩ (fun t => t.pc = seekHead pcap ∧
      DeleteSeek g t.regs sp script pattern last (cur + word size) pdata z pcap size rest
        (found + 1) ∧ t.mem = storeLE 8 m (sp + 64#64) (cur + word size)) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  obtain ⟨⟨top, r19, r20, r21, r23, r24, r26, gp, tp⟩, r8, r18, r22, r16, form⟩ := seek
  have signed := Counts.signed (n := rest) (by omega)
  have next : word found + 1#64 = word (found + 1) := Counts.add found 1
  have sign := Counts.signed few
  have dist : last + -(cur + word size) = word rest := by
    rw [stop, split, ← Counts.add, ← BitVec.add_assoc, BitVec.add_comm (cur + word size),
      ← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel]
  have value := Counts.value (n := sizeField pcap size) (by unfold sizeField; split <;> omega)
  rcases form with ⟨rfl, rfl, le, r17, r29⟩ | ⟨some, r6, r28⟩
  · have le2 : ¬ 28 < sizeField 0 size := by rw [sizeField, ite_eq_left rfl]; omega
    rv_steps 2 linked ex room [top, length, r8, r19, r20, r23, r16, next, dist, sign, signed,
      value, le2]
    refine ⟨_, .refl, rfl, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_,
      .inl ⟨rfl, rfl, le, ?_, ?_⟩⟩, rfl⟩ <;> simp [put_apply, *]
  · have gt : 28 < sizeField pcap size := by rw [sizeField, ite_eq_right some]; omega
    rv_steps 2 linked ex room [top, length, r8, r19, r20, r23, r16, next, dist, sign, signed,
      value, gt]
    refine ⟨_, .refl, (ite_eq_right some).symm, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_,
      ?_, ?_, .inr ⟨some, ?_, ?_⟩⟩, rfl⟩ <;> simp [put_apply, *]

end BtcLean.Impl.ISA.RV64.CoreSpend
