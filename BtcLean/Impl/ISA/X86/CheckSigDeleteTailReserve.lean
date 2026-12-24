import BtcLean.Impl.ISA.X86.CheckSigDeleteReserve

/-!
  # Making room for the unread rest on x86-64

  After a match FindAndDelete appends the rest of the script that was not
  scanned. The compiler has a second copy of the insertion for this step.

  Checked claims:
  * The rest is appended directly if it fits.
  * Otherwise the result asks for one and a half times the new length.
  * A new block is recorded in the object before the copy starts.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r g : Nat → Word} {f : Flags}
  {sp fs src data a : Word} {n k c found : Nat}

/-- The registers while `n` unread bytes from `src` are appended. -/
structure TailCopy (r : Nat → Word) (src : Word) (n found : Nat) : Prop where
  /-- RBX: the first unread byte. -/
  first : r 3 = src
  /-- RBP: the number of bytes. -/
  count : r 5 = word n
  /-- R12: the same after sign extension. -/
  wide : r 12 = word n
  /-- R13: the number of matches. -/
  found : r 13 = word found
  /-- R15: the end of the script. -/
  last : r 15 = src + word n

/-- An inline result has room or moves to the heap. -/
theorem tailInline (linked : Linked p m) (room : StackRoom p 4112 192 0 sp) (top : r 4 = sp)
    (copy : TailCopy r src n found) (some : 0 < found) (few : found < 2 ^ 32)
    (field : readLE m (sp + 8#64) 4 = word k) (short : k ≤ 28) (small : n < 2 ^ 30) :
    CheckedArrives p ⟨delete + 895, r, f, m, fs⟩ (fun t => ∃ heap, TailCopy t.regs src n found ∧
      (k + n ≤ 28 ∧ Calling sp fs t.regs heap (HeapService.move).base (delete + 968) t ∧
          t.regs 2 = 0 ∧ readLE heap sp 8 = sp + 80#64 + word k ∧
          Changes (spots sp [(0, 8)]) m heap ∨
        28 < k + n ∧ Calling sp fs t.regs heap (HeapService.malloc).base (delete + 1467) t ∧
          t.regs 7 = word (slack (k + n)) ∧ t.regs 14 = word (slack (k + n)) ∧ heap = m)) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  obtain ⟨first, count, wide, r13, last⟩ := copy
  have low := Counts.low (n := k) (by omega)
  have lown := Counts.low (n := n) (by omega)
  have lowf := Counts.low few
  have low2 := Counts.low (n := k + n) (by omega)
  have low3 := Counts.low (n := slack (k + n)) (by unfold slack; omega)
  have low4 := Counts.low (n := (k + n) / 2) (by omega)
  have half := Counts.half (n := k + n) (by omega)
  have sum : word ((k + n) / 2) + word (k + n) = word (slack (k + n)) := Counts.add _ _
  have total : word k + word n = word (k + n) := Counts.add _ _
  have value := Counts.value (n := k) (by omega)
  have value2 := Counts.value (n := k + n) (by omega)
  have value3 := Counts.value (n := slack (k + n)) (by unfold slack; omega)
  have direct := Counts.inline (n := k) (by omega)
  have direct2 := Counts.inline (n := k + n) (by omega)
  have direct3 := Counts.inline (n := slack (k + n)) (by unfold slack; omega)
  have match_ : (word found == 0#64) = false := by
    rw [show 0#64 = word 0 from rfl, Counts.same (by omega) (by decide)]
    simpa using some.ne'
  x86_steps 3 linked ex room [top, r13, lowf, match_, field, count, low, lown, low2, value, value2,
    direct, direct2, short, Counts.low28, total, decide_true, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte]
  by_cases big : k + n ≤ 28
  · simp only [big, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    x86_walk linked ex room [top, field, low, BitVec.sub_self]
    refine ⟨by dsimp only; decide, _, .refl, _, ?_, .inl ⟨⟨?_, rfl,
      by rw [linkSlot_eq], ?_, fun _ _ => rfl⟩, ?_, ?_, ?_⟩⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [put_apply, *]
    · dsimp only; decide
    · rw [linkSlot_eq]; rfl
    · simp [put_apply]
    · x86_norm [word]
    · spot_changes
  · have large : decide (slack (k + n) ≤ 28) = false := by
      rw [decide_eq_false_iff_not]; unfold slack; omega
    simp only [big, decide_false, Bool.not_false, ↓reduceIte]
    x86_walk linked ex room [top, half, low2, low4, sum, low3, value3, direct3, large,
      Counts.low28, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, _, ?_, .inr ⟨by omega, ⟨?_, rfl,
      by rw [linkSlot_eq], ?_, fun _ _ => rfl⟩, ?_, ?_, rfl⟩⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [put_apply, *]
    · dsimp only; decide
    · rw [linkSlot_eq]; rfl
    all_goals simp [put_apply]

/-- A result with a block has room or asks for a larger block. -/
theorem tailExternal (linked : Linked p m) (room : StackRoom p 4112 192 0 sp) (top : r 4 = sp)
    (copy : TailCopy r src n found) (some : 0 < found) (few : found < 2 ^ 32)
    (field : readLE m (sp + 8#64) 4 = word (k + 29)) (ptr : readLE m (sp + 80#64) 8 = data)
    (cap : readLE m (sp + 88#64) 4 = word c) (big : c < 2 ^ 31) (large : 28 < c)
    (small : n < 2 ^ 29) (short : k < 2 ^ 29) :
    CheckedArrives p ⟨delete + 895, r, f, m, fs⟩ (fun t => ∃ heap, TailCopy t.regs src n found ∧
      (k + n ≤ c ∧ Calling sp fs t.regs heap (HeapService.move).base (delete + 968) t ∧
          t.regs 2 = 0 ∧ readLE heap sp 8 = data + word k ∧
          Changes (spots sp [(0, 8)]) m heap ∨
        c < k + n ∧ Calling sp fs t.regs heap (HeapService.realloc).base (delete + 1241) t ∧
          t.regs 7 = data ∧ t.regs 6 = word (slack (k + n)) ∧
          readLE heap sp 4 = word (slack (k + n)) ∧ readLE heap (sp + 8#64) 8 = word k ∧
          Changes (spots sp [(0, 4), (8, 8)]) m heap)) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  obtain ⟨first, count, wide, r13, last⟩ := copy
  have low := Counts.low (n := k + 29) (by omega)
  have lowk := Counts.low (n := k) (by omega)
  have lowf := Counts.low few
  have low2 := Counts.low (n := k + n) (by omega)
  have low3 := Counts.low (n := slack (k + n)) (by unfold slack; omega)
  have low4 := Counts.low (n := (k + n) / 2) (by omega)
  have low5 := Counts.low (n := c) (by omega)
  have half := Counts.half (n := k + n) (by omega)
  have sum : word ((k + n) / 2) + word (k + n) = word (slack (k + n)) := Counts.add _ _
  have total : word k + word n = word (k + n) := Counts.add _ _
  have value := Counts.value (n := k + 29) (by omega)
  have value2 := Counts.value (n := k + n) (by omega)
  have value3 := Counts.value (n := slack (k + n)) (by unfold slack; omega)
  have value4 := Counts.value (n := c) (by omega)
  have signedk := Counts.signed (n := k) (by omega)
  have direct := Counts.inline (n := k + 29) (by omega)
  have direct3 := Counts.inline (n := slack (k + n)) (by unfold slack; omega)
  have match_ : (word found == 0#64) = false := by
    rw [show 0#64 = word 0 from rfl, Counts.same (by omega) (by decide)]
    simpa using some.ne'
  x86_steps 3 linked ex room [top, r13, lowf, match_, field, count, ptr, cap, low, lowk, low2, low5,
    value, value2, value4, direct, signedk, Counts.biased, Counts.unbias, Counts.low28, total,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  by_cases more : c < k + n
  · have wide2 : decide (slack (k + n) ≤ 28) = false := by
      rw [decide_eq_false_iff_not]; unfold slack; omega
    simp only [more, decide_true, ↓reduceIte]
    x86_walk linked ex room [top, half, low2, low4, sum, low3, value3, direct3, wide2,
      Counts.low28, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, _, ?_, .inr ⟨⟨?_, rfl,
      by rw [linkSlot_eq], ?_, fun _ _ => rfl⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [put_apply, *]
    · dsimp only; decide
    · rw [linkSlot_eq]; rfl
    · simp [put_apply]
    · simp [put_apply]
    · x86_norm [low3]
    · x86_norm [word]
    · spot_changes
  · simp only [more, decide_false, Bool.false_eq_true, ↓reduceIte]
    x86_walk linked ex room [top]
    refine ⟨by dsimp only; decide, _, .refl, _, ?_, .inl ⟨by omega, ⟨?_, rfl,
      by rw [linkSlot_eq], ?_, fun _ _ => rfl⟩, ?_, ?_, ?_⟩⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [put_apply, *]
    · dsimp only; decide
    · rw [linkSlot_eq]; rfl
    · simp [put_apply]
    · x86_norm [word]
    · spot_changes

/-- The larger block is recorded and the copy starts. -/
theorem tailExtended (linked : Linked p m) (room : StackRoom p 4112 192 0 sp) (top : r 4 = sp)
    (copy : TailCopy r src n found) (block : r 0 = a) (nonzero : a ≠ 0)
    (want : readLE m sp 4 = word c) (old : readLE m (sp + 8#64) 8 = word k) (big : c < 2 ^ 31) :
    CheckedArrives p ⟨delete + 1241, r, f, m, fs⟩ (fun t => ∃ heap, TailCopy t.regs src n found ∧
      Calling sp fs t.regs heap (HeapService.move).base (delete + 968) t ∧ t.regs 2 = 0 ∧
      readLE heap sp 8 = a + word k ∧ readLE heap (sp + 80#64) 8 = a ∧
      readLE heap (sp + 88#64) 4 = word c ∧ Changes (spots sp [(0, 8), (80, 12)]) m heap) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  have lowc := Counts.low (n := c) (by omega)
  have live : (a == 0#64) = false := beq_eq_false_iff_ne.mpr nonzero
  obtain ⟨first, count, wide, r13, last⟩ := copy
  x86_walk linked ex room [top, want, old, block, live, lowc, Bool.false_eq_true, ↓reduceIte]
  refine ⟨by dsimp only; decide, _, .refl, _, ?_, ⟨?_, rfl, by rw [linkSlot_eq], ?_,
    fun _ _ => rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [put_apply, *]
  · dsimp only; decide
  · rw [linkSlot_eq]; rfl
  · simp [put_apply]
  · x86_norm [word]
  · x86_norm [word]
  · x86_norm [lowc]
  · spot_changes

/-- The first block is recorded and the copy starts. -/
theorem tailFilled (linked : Linked p m) (room : StackRoom p 4112 192 0 sp) (top : r 4 = sp)
    (copy : TailCopy r src n found) (block : r 1 = a) (length : r 0 = word k)
    (want : r 14 = word c) (field : readLE m (sp + 8#64) 4 = word k) (short : k ≤ 28)
    (big : c < 2 ^ 31) :
    CheckedArrives p ⟨delete + 1520, r, f, m, fs⟩ (fun t => ∃ heap, TailCopy t.regs src n found ∧
      Calling sp fs t.regs heap (HeapService.move).base (delete + 968) t ∧ t.regs 2 = 0 ∧
      readLE heap sp 8 = a + word k ∧ readLE heap (sp + 80#64) 8 = a ∧
      readLE heap (sp + 88#64) 4 = word c ∧ readLE heap (sp + 108#64) 4 = word (k + 29) ∧
      Changes (spots sp [(0, 8), (80, 12), (108, 4)]) m heap) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  have lowc := Counts.low (n := c) (by omega)
  have lowk := Counts.low (n := k) (by omega)
  have low := Counts.low (n := k + 29) (by omega)
  have bias : word k + 29#64 = word (k + 29) := Counts.add k 29
  obtain ⟨first, count, wide, r13, last⟩ := copy
  x86_walk linked ex room [top, want, length, field, block, lowc, lowk, low, bias]
  refine ⟨by dsimp only; decide, _, .refl, _, ?_, ⟨?_, rfl, by rw [linkSlot_eq], ?_,
    fun _ _ => rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [put_apply, *]
  · dsimp only; decide
  · rw [linkSlot_eq]; rfl
  · simp [put_apply]
  · x86_norm [word]
  · x86_norm [word]
  · x86_norm [lowc]
  · x86_norm [lowk, bias, low]
  · spot_changes

end BtcLean.Impl.ISA.X86.CheckSig
