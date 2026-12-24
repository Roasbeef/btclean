import BtcLean.Impl.ISA.X86.CheckSigDeleteReserve

/-!
  # Growing a deletion result with a heap block on x86-64

  Once the new script has a block, the insertion compares the new length
  with its stored capacity and calls realloc if needed.

  Checked claims:
  * The block grows to one and a half times the new length.
  * The new address and capacity are stored before the copy starts.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r g : Nat → Word} {f : Flags}
  {sp fs src data a : Word} {n k c : Nat}

/-- A result with a block has room or asks for a larger block. -/
theorem deleteExternal (linked : Linked p m) (room : StackRoom p 4112 192 0 sp) (top : r 4 = sp)
    (first : r 3 = src) (last : r 12 = src + word n)
    (field : readLE m (sp + 8#64) 4 = word (k + 29)) (ptr : readLE m (sp + 80#64) 8 = data)
    (cap : readLE m (sp + 88#64) 4 = word c) (some : 28 < c) (big : c < 2 ^ 31) (fits : k ≤ c)
    (small : n < 2 ^ 29) (short : k < 2 ^ 29) :
    CheckedArrives p ⟨delete + 451, r, f, m, fs⟩ (fun t => ∃ heap, DeleteCopy t.regs r src n ∧
      (k + n ≤ c ∧ Calling sp fs t.regs heap (HeapService.move).base (delete + 209) t ∧
          t.regs 2 = 0 ∧ readLE heap sp 8 = data + word k ∧
          Changes (spots sp [(0, 8)]) m heap ∨
        c < k + n ∧ Calling sp fs t.regs heap (HeapService.realloc).base (delete + 625) t ∧
          t.regs 7 = data ∧ t.regs 6 = word (slack (k + n)) ∧
          readLE heap (sp + 8#64) 4 = word (slack (k + n)) ∧
          readLE heap (sp + 32#64) 4 = word n ∧ readLE heap (sp + 40#64) 8 = word k ∧
          Changes (spots sp [(0, 12), (32, 16)]) m heap)) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  have low := Counts.low (n := k + 29) (by omega)
  have lowk := Counts.low (n := k) (by omega)
  have lown := Counts.low (n := n) (by omega)
  have low2 := Counts.low (n := k + n) (by omega)
  have low3 := Counts.low (n := slack (k + n)) (by unfold slack; omega)
  have low4 := Counts.low (n := (k + n) / 2) (by omega)
  have low5 := Counts.low (n := c) (by omega)
  have half := Counts.half (n := k + n) (by omega)
  have sum : word ((k + n) / 2) + word (k + n) = word (slack (k + n)) := Counts.add _ _
  have total : word n + word k = word (k + n) := by rw [Counts.add, Nat.add_comm]
  have value2 := Counts.value (n := k + n) (by omega)
  have value3 := Counts.value (n := slack (k + n)) (by unfold slack; omega)
  have value4 := Counts.value (n := c) (by omega)
  have signed := Counts.signed (n := n) (by omega)
  have signedk := Counts.signed (n := k) (by omega)
  have direct3 := Counts.inline (n := slack (k + n)) (by unfold slack; omega)
  x86_steps 2 linked ex room [top, first, last, Counts.distance, field, low, lowk, lown, low2, low5,
    value2, value4, ptr, cap, signedk, Counts.unbias, total]
  by_cases more : c < k + n
  · have large : decide (slack (k + n) ≤ 28) = false := by
      rw [decide_eq_false_iff_not]; unfold slack; omega
    simp only [more, decide_true, ↓reduceIte]
    x86_walk linked ex room [top, first, half, low2, low4, sum, low3, value3, direct3, large,
      Counts.low28, lown, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, _, ⟨?_, ?_, ?_, ?_⟩, .inr ⟨⟨?_, rfl,
      by rw [linkSlot_eq], ?_, fun _ _ => rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · simp [put_apply, first]
    · simp [put_apply]
    · simp [put_apply, last]
    · simp [put_apply]
    · dsimp only; decide
    · rw [linkSlot_eq]; rfl
    · simp [put_apply]
    · simp [put_apply]
    · x86_norm [low3]
    · x86_norm [lown]
    · x86_norm [lown]
    · spot_changes
  · simp only [more, decide_false, Bool.false_eq_true, ↓reduceIte]
    x86_walk linked ex room [top, first, signed]
    refine ⟨by dsimp only; decide, _, .refl, _, ⟨?_, ?_, ?_, ?_⟩, .inl ⟨by omega, ⟨?_, rfl,
      by rw [linkSlot_eq], ?_, fun _ _ => rfl⟩, ?_, ?_, ?_⟩⟩
    · simp [put_apply, first]
    · simp [put_apply]
    · simp [put_apply, last]
    · simp [put_apply]
    · dsimp only; decide
    · rw [linkSlot_eq]; rfl
    · simp [put_apply]
    · x86_norm [word]
    · spot_changes

/-- The new block is recorded and the copy starts. -/
theorem deleteExtended (linked : Linked p m) (room : StackRoom p 4112 192 0 sp) (top : r 4 = sp)
    (copy : DeleteCopy r g src n) (block : r 0 = a) (nonzero : a ≠ 0)
    (want : readLE m (sp + 8#64) 4 = word c) (many : readLE m (sp + 32#64) 4 = word n)
    (old : readLE m (sp + 40#64) 8 = word k) (big : c < 2 ^ 31) (small : n < 2 ^ 30) :
    CheckedArrives p ⟨delete + 625, r, f, m, fs⟩ (fun t => ∃ heap, DeleteCopy t.regs g src n ∧
      Calling sp fs t.regs heap (HeapService.move).base (delete + 209) t ∧ t.regs 2 = 0 ∧
      readLE heap sp 8 = a + word k ∧ readLE heap (sp + 80#64) 8 = a ∧
      readLE heap (sp + 88#64) 4 = word c ∧ Changes (spots sp [(0, 8), (80, 12)]) m heap) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  have lown := Counts.low (n := n) (by omega)
  have lowc := Counts.low (n := c) (by omega)
  have signed := Counts.signed (n := n) (by omega)
  have live : (a == 0#64) = false := beq_eq_false_iff_ne.mpr nonzero
  obtain ⟨first, count, last, kept⟩ := copy
  x86_walk linked ex room [top, want, many, old, block, live, lown, lowc, signed,
    Bool.false_eq_true, ↓reduceIte]
  refine ⟨by dsimp only; decide, _, .refl, _, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, rfl, by rw [linkSlot_eq],
    ?_, fun _ _ => rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp [put_apply, first]
  · simp [put_apply, count]
  · simp [put_apply, last]
  · simpa [put_apply] using kept
  · dsimp only; decide
  · rw [linkSlot_eq]; rfl
  · simp [put_apply]
  · x86_norm [word]
  · x86_norm [word]
  · x86_norm [lowc]
  · spot_changes

end BtcLean.Impl.ISA.X86.CheckSig
