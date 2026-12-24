import BtcLean.Impl.ISA.X86.CheckSigDeleteStart
import BtcLean.Impl.ISA.X86.CheckSigInsertEnter

/-!
  # Making room in the deletion result on x86-64

  Each pass appends the bytes between two iterators to the new script.
  The first block of the insertion compares the new length with the
  capacity.

  Checked claims:
  * Without enough room the result asks for one and a half times the new
    length.
  * Otherwise the copy starts behind the old bytes.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp fs src data : Word} {n k c : Nat}

/-- The registers during the copy of `n` bytes from `src`. The registers
of the whole scan are those of `g`. -/
structure DeleteCopy (r g : Nat → Word) (src : Word) (n : Nat) : Prop where
  /-- RBX: the source. -/
  first : r 3 = src
  /-- RBP: the number of bytes. -/
  count : r 5 = word n
  /-- R12: the end of the source. -/
  last : r 12 = src + word n
  /-- R13 to R15 belong to the scan. -/
  kept : ∀ j ∈ [13, 14, 15], r j = g j

/-- An inline result has room or moves to the heap. -/
theorem deleteInline (linked : Linked p m) (room : StackRoom p 4112 192 0 sp) (top : r 4 = sp)
    (first : r 3 = src) (size : r 6 = word k) (last : readLE m (sp + 72#64) 8 = src + word n)
    (field : readLE m (sp + 8#64) 4 = word k) (ref : readLE m (sp + 24#64) 8 = sp + 80#64)
    (short : k ≤ 28) (small : n < 2 ^ 30) :
    CheckedArrives p ⟨delete + 149, r, f, m, fs⟩ (fun t => ∃ heap, DeleteCopy t.regs r src n ∧
      (k + n ≤ 28 ∧ Calling sp fs t.regs heap (HeapService.move).base (delete + 209) t ∧
          t.regs 2 = 0 ∧ readLE heap sp 8 = sp + 80#64 + word k ∧
          Changes (spots sp [(0, 8)]) m heap ∨
        28 < k + n ∧ Calling sp fs t.regs heap (HeapService.malloc).base (delete + 698) t ∧
          t.regs 7 = word (slack (k + n)) ∧ readLE heap sp 4 = word (slack (k + n)) ∧
          readLE heap (sp + 32#64) 4 = word n ∧ Changes (spots sp [(0, 4), (32, 4)]) m heap)) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  have low := Counts.low (n := k) (by omega)
  have lown := Counts.low (n := n) (by omega)
  have low2 := Counts.low (n := k + n) (by omega)
  have low3 := Counts.low (n := slack (k + n)) (by unfold slack; omega)
  have low4 := Counts.low (n := (k + n) / 2) (by omega)
  have half := Counts.half (n := k + n) (by omega)
  have sum : word ((k + n) / 2) + word (k + n) = word (slack (k + n)) := Counts.add _ _
  have total : word n + word k = word (k + n) := by rw [Counts.add, Nat.add_comm]
  have value2 := Counts.value (n := k + n) (by omega)
  have value3 := Counts.value (n := slack (k + n)) (by unfold slack; omega)
  have signed := Counts.signed (n := n) (by omega)
  have direct2 := Counts.inline (n := k + n) (by omega)
  have direct3 := Counts.inline (n := slack (k + n)) (by unfold slack; omega)
  x86_steps 1 linked ex room [top, first, size, last, Counts.distance, field, low, lown, low2,
    value2, direct2, Counts.low28, total, ↓reduceIte]
  by_cases big : k + n ≤ 28
  · simp only [big, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    x86_walk linked ex room [top, first, field, ref, low, signed]
    refine ⟨by dsimp only; decide, _, .refl, _, ⟨?_, ?_, ?_, ?_⟩, .inl ⟨⟨?_, rfl,
      by rw [linkSlot_eq], ?_, fun _ _ => rfl⟩, ?_, ?_, ?_⟩⟩
    · simp [put_apply, first]
    · simp [put_apply]
    · simp [put_apply]
    · simp [put_apply]
    · dsimp only; decide
    · rw [linkSlot_eq]; rfl
    · simp [put_apply]
    · x86_norm [BitVec.add_comm]
    · spot_changes
  · have large : decide (slack (k + n) ≤ 28) = false := by
      rw [decide_eq_false_iff_not]; unfold slack; omega
    simp only [big, decide_false, Bool.not_false, ↓reduceIte]
    x86_walk linked ex room [top, first, half, low2, low4, sum, low3, value3, direct3, large,
      Counts.low28, lown, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, _, ⟨?_, ?_, ?_, ?_⟩, .inr ⟨by omega, ⟨?_, rfl,
      by rw [linkSlot_eq], ?_, fun _ _ => rfl⟩, ?_, ?_, ?_, ?_⟩⟩
    · simp [put_apply, first]
    · simp [put_apply]
    · simp [put_apply]
    · simp [put_apply]
    · dsimp only; decide
    · rw [linkSlot_eq]; rfl
    · simp [put_apply]
    · x86_norm [low3]
    · x86_norm [lown]
    · spot_changes

end BtcLean.Impl.ISA.X86.CheckSig
