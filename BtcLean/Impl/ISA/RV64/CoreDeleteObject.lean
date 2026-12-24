import BtcLean.Impl.ISA.PieceCopy
import BtcLean.Impl.ISA.RV64.CoreDeleteTail

/-!
  # Replacing the script object on RV64

  After the scan FindAndDelete either drops its result or puts it in the
  place of the script. The replaced buffer is released first.

  Checked claims:
  * Without a match the result's block is released, if it has one.
  * With a match the script's old block is released, if it has one.
  * The result object is copied over the script object.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open X86 (Counts.low Counts.value Counts.signed Counts.add)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp script data dst src : Word}
  {cap size n o w : Nat} {done : Nat → Prop}

/-- Without a match the result is dropped. -/
theorem dropResult (linked : Linked p m) (room : Room p 4096 224 0 sp) (top : r 2 = sp)
    (none : r 19 = 0#64) (field : r 22 = word (sizeField cap size)) (small : size < 2 ^ 31)
    (form : cap = 0 → size ≤ 28) (ptr : cap ≠ 0 → readLE m (sp + 72#64) 8 = data) :
    CheckedArrives p ⟨delete + 536, r, m⟩ (fun t =>
      cap = 0 ∧ t.pc = delete + 772 ∧ t.mem = m ∧ (∀ j ∈ [2, 3, 4, 19], t.regs j = r j) ∨
      cap ≠ 0 ∧ Calling sp r m (HeapService.free).base (delete + 840) t ∧ t.regs 10 = data) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  have value := Counts.value (n := sizeField cap size) (by unfold sizeField; split <;> omega)
  by_cases inline : cap = 0
  · have le : sizeField cap size ≤ 28 := by rw [sizeField, ite_eq_left inline]; exact form inline
    rv_steps 2 linked ex linked [none, field, value, le, beq_self_eq_true]
    exact ⟨_, .refl, .inl ⟨inline, rfl, rfl, by simp [put_apply]⟩⟩
  · have gt : ¬ sizeField cap size ≤ 28 := by rw [sizeField, ite_eq_right inline]; omega
    rv_steps 3 linked ex room [top, none, field, value, gt, ptr inline, beq_self_eq_true]
    refine ⟨_, .refl, .inr ⟨inline, ⟨?_, rfl, rfl, top, by simp [saved, put_apply]⟩, rfl⟩⟩
    dsimp only; decide

/-- With a match the script's block is released first. -/
theorem releaseOld (linked : Linked p m) (script_ : r 24 = script)
    (access : Span p.readable script 32) (align : script.toNat % 8 = 0)
    (field : readLE m (script + 28#64) 4 = word (sizeField cap size)) (small : size < 2 ^ 30)
    (form : cap = 0 → size ≤ 28) (ptr : cap ≠ 0 → readLE m script 8 = data) :
    CheckedArrives p ⟨delete + 624, r, m⟩ (fun t =>
      cap = 0 ∧ t.pc = delete + 634 ∧ t.mem = m ∧
        (∀ j ∈ [2, 3, 4, 18, 19, 24], t.regs j = r j) ∨
      cap ≠ 0 ∧ Calling (r 2) r m (HeapService.free).base (delete + 900) t ∧
        t.regs 10 = data) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  have a0 := first_access access align 8 (by decide) (by decide)
  have a28 := field_access access align 28#64 4 (by decide) (by decide)
  have value := Counts.value (n := sizeField cap size) (by unfold sizeField; split <;> omega)
  have sign := Counts.signed (n := sizeField cap size) (by unfold sizeField; split <;> omega)
  by_cases inline : cap = 0
  · have le : ¬ 28 < sizeField cap size := by
      rw [sizeField, ite_eq_left inline]
      exact Nat.not_lt.mpr (form inline)
    rv_steps 1 linked ex linked [script_, field, value, sign, le]
    exact ⟨_, .refl, .inl ⟨inline, rfl, rfl, by simp [put_apply]⟩⟩
  · have gt : 28 < sizeField cap size := by rw [sizeField, ite_eq_right inline]; omega
    rv_steps 2 linked ex linked [script_, field, value, sign, gt, ptr inline]
    refine ⟨_, .refl, .inr ⟨inline, ⟨?_, rfl, rfl, rfl, by simp [saved, put_apply]⟩, rfl⟩⟩
    dsimp only; decide

/-- The code behind the two calls of free jumps back. -/
theorem released (linked : Linked p m) :
    CheckedArrives p ⟨delete + 840, r, m⟩ (fun t => t = ⟨delete + 772, r, m⟩) ∧
      CheckedArrives p ⟨delete + 900, r, m⟩ (fun t => t = ⟨delete + 634, r, m⟩) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  constructor
  · rv_steps 1 linked ex linked [BitVec.add_zero]
    exact ⟨_, .refl, rfl⟩
  · rv_steps 1 linked ex linked [BitVec.add_zero]
    exact ⟨_, .refl, rfl⟩

/-- A four-byte store ignores a sign extension. -/
private theorem store_signed (m : Memory) (a v : Word) :
    storeLE 4 m a ((v.truncate 32).signExtend 64) = storeLE 4 m a v := by
  funext x
  simp only [storeLE]
  split
  · rename_i lt
    have cases4 : (x - a).toNat = 0 ∨ (x - a).toNat = 1 ∨ (x - a).toNat = 2 ∨
        (x - a).toNat = 3 := by omega
    rcases cases4 with h | h | h | h <;> rw [h] <;> bv_decide
  · rfl

/-- One more word is copied. It may have been loaded at the start. -/
private theorem loaded (h : PieceCopy m heap dst src n done) (apart : DisjointRead dst n src n)
    (o : Word) (small : w ≤ 8) (fit : o.toNat + w ≤ n) (short : n < 2 ^ 64) :
    PieceCopy m (storeLE w heap (dst + o) (readLE m (src + o) w)) dst src n
      (fun j => done j ∨ o.toNat ≤ j ∧ j < o.toNat + w) := by
  have gap := apart.field o.toNat w fit
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at gap
  rw [← h.changes.read (.single gap)]
  exact h.moveAt apart short small o fit

/-- The result object moves into the script object. -/
theorem copyObject (linked : Linked p m) (room : Room p 4096 224 0 sp) (top : r 2 = sp)
    (script_ : r 24 = script) (access : Span p.writable script 32) (align : script.toNat % 8 = 0)
    (apart : DisjointRead script 32 (sp + 72#64) 32) (size : r 18 = readLE m (sp + 100#64) 4) :
    CheckedArrives p ⟨delete + 634, r, m⟩ (fun t => t.pc = delete + 772 ∧
      (∀ j ∈ [2, 3, 4, 19], t.regs j = r j) ∧
      PieceCopy m t.mem script (sp + 72#64) 32 fun _ => True) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  have w0 := first_access access align 8 (by decide) (by decide)
  have w8 := field_access access align 8#64 8 (by decide) (by decide)
  have w16 := field_access access align 16#64 8 (by decide) (by decide)
  have w24 := field_access access align 24#64 4 (by decide) (by decide)
  have w28 := field_access access align 28#64 4 (by decide) (by decide)
  have miss (k n : Nat) (h : Memory) (o x v : Word)
      (fit : o.toNat + k ≤ 32 ∧ 72 ≤ x.toNat ∧ x.toNat + n ≤ 104) :
      readLE (storeLE k h (script + o) v) (sp + x) n = readLE h (sp + x) n := by
    have gap := (apart.storeField o.toNat k fit.1).field (x.toNat - 72) n (by omega)
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc,
      show 72#64 + BitVec.ofNat 64 (x.toNat - 72) = x from BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)] at gap
    exact gap.read_store h v
  have miss0 (n : Nat) (h : Memory) (x v : Word) (fit : 72 ≤ x.toNat ∧ x.toNat + n ≤ 104) :
      readLE (storeLE 8 h script v) (sp + x) n = readLE h (sp + x) n := by
    simpa using miss 8 n h 0#64 x v ⟨by decide, fit⟩
  rv_steps 6 linked ex room [top, script_, size, miss, miss0, store_signed]
  refine ⟨_, .refl, rfl, by simp [put_apply], ?_⟩
  have copy := ((((PieceCopy.start (m := m) (dst := script) (src := sp + 72#64) (n := 32)).moveAt
    apart (by decide) (w := 4) (by decide) 28#64 (by decide)
    |> (loaded · apart (w := 8) 0#64 (by decide) (by decide) (by decide)))
    |> (loaded · apart (w := 4) 24#64 (by decide) (by decide) (by decide)))
    |> (loaded · apart (w := 8) 8#64 (by decide) (by decide) (by decide)))
    |> (loaded · apart (w := 8) 16#64 (by decide) (by decide) (by decide))
  simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at copy
  refine copy.all fun j lt => ?_
  simp only [BitVec.reduceToNat]
  omega

end BtcLean.Impl.ISA.RV64.CoreSpend
