import BtcLean.Impl.ISA.RV64.CoreDeleteCopy
import BtcLean.Impl.ISA.RV64.CoreDeleteTail

/-!
  # Copying the rest of the script on RV64

  Checked claims:
  * The size field of the result rises by the length of the rest.
  * The loop copies every byte in order.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open X86 (Counts.signed Counts.add)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {g r : Nat → Word}
  {sp script src dst : Word} {total found n i : Nat}

/-- The rest is counted. -/
theorem tailCount (linked : Linked p m) (room : Room p 4096 224 0 sp)
    (waits : TailWaits g r sp script src found n) (place : r 20 = dst)
    (field : readLE m (sp + 100#64) 4 = word total) (small : total + n < 2 ^ 31) :
    CheckedArrives p ⟨delete + 592, r, m⟩ (fun t =>
      t.pc = (if n = 0 then delete + 624 else delete + 606) ∧
      t.regs 18 = word (total + n) ∧ (0 < n → t.regs 9 = dst + word n) ∧
      (∀ j ∈ [2, 3, 4, 8, 19, 20, 24], t.regs j = r j) ∧
      t.mem = storeLE 4 m (sp + 100#64) (word (total + n))) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  obtain ⟨top, r8, r9, r18, -, r23, -⟩ := waits
  have sign := Counts.signed small
  have sign2 := Counts.signed (n := total) (by omega)
  have sum : word total + word n = word (total + n) := Counts.add ..
  have none : (src + word n == src) = decide (n = 0) := by
    have := same_place src (i := n) (j := 0) (by omega) (by decide)
    rwa [show src + word 0 = src from BitVec.add_zero _] at this
  rv_steps 2 linked ex room [top, field, r8, r23, r18, sum, sign, sign2, none]
  by_cases zero : n = 0
  · simp only [zero, decide_true, ↓reduceIte]
    exact ⟨_, .refl, rfl, by simp [put_apply], by simp, by simp [put_apply], rfl⟩
  · simp only [zero, decide_false, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 linked ex room [r9, place, BitVec.add_comm (word n)] 606
    exact ⟨_, .refl, rfl, by simp [put_apply], by simp [put_apply], by simp [put_apply], rfl⟩

/-- One byte of the rest is copied. -/
private theorem tailStep (linked : Linked p heap) (r8 : r 8 = src + word i)
    (r20 : r 20 = dst + word i) (r9 : r 9 = dst + word n) (lt : i < n) (small : n < 2 ^ 32)
    (read : Span p.readable src n) (write : Span p.writable dst n) :
    CheckedArrives p ⟨delete + 606, r, heap⟩ (fun t =>
      t.pc = (if i + 1 = n then delete + 622 else delete + 606) ∧
      (∃ v : Word, v.truncate 8 = heap (src + word i) ∧
        t.mem = storeLE 1 heap (dst + word i) v) ∧
      t.regs 8 = src + word (i + 1) ∧ t.regs 20 = dst + word (i + 1) ∧
      ∀ j ∈ [2, 3, 4, 9, 19, 24], t.regs j = r j) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  have next : word i + 1#64 = word (i + 1) := Counts.add i 1
  have rd : DataAccess p.readable (src + word i) 1 :=
    ⟨Nat.mod_one _, read.field i 1 (by omega)⟩
  have wr : DataAccess p.writable (dst + word i) 1 :=
    ⟨Nat.mod_one _, write.field i 1 (by omega)⟩
  rv_block linked
  rv_norm [r8, r20, next]
  refine ⟨rd, store_next linked ex wr fun linked => ?_⟩
  rv_block linked
  rv_norm [r9, bne, same_place dst (i := n) (j := i + 1) (by omega) (by omega)]
  refine ⟨_, .refl, ?_, ⟨_, byte_low _, rfl⟩, rfl, rfl, by simp [put_apply]⟩
  by_cases h : i + 1 = n
  · simp [h]
  · simp [h, Ne.symm h]

/-- From a nonempty range the loop reaches +624 with a complete copy. -/
theorem tailLoop (linked : Linked p m) (room : Room p 4096 224 0 sp) (top : r 2 = sp)
    (r8 : r 8 = src) (r20 : r 20 = dst) (r9 : r 9 = dst + word n) (pos : 0 < n)
    (small : n < 2 ^ 32) (read : Span p.readable src n) (write : Span p.writable dst n)
    (apart : DisjointRead dst n src n) (gap : DisjointRead dst n (sp + 100#64) 4)
    (field : readLE m (sp + 100#64) 4 = word total) (bound : total < 2 ^ 31) :
    CheckedArrives p ⟨delete + 606, r, m⟩ (fun t => t.pc = delete + 624 ∧
      ByteCopy m t.mem dst src n n ∧ t.regs 18 = word total ∧
      ∀ j ∈ [2, 3, 4, 19, 24], t.regs j = r j) := by
  suffices ∀ i ≤ n, ∃ t, CheckedTrace p ⟨delete + 606, r, m⟩ t ∧
      t.pc = (if i = n then delete + 622 else delete + 606) ∧
      ByteCopy m t.mem dst src n i ∧ t.regs 8 = src + word i ∧ t.regs 20 = dst + word i ∧
      ∀ j ∈ [2, 3, 4, 9, 19, 24], t.regs j = r j by
    obtain ⟨⟨c, r2, heap⟩, path, pc, copied, -, -, kept⟩ := this n le_rfl
    obtain rfl : c = delete + 622 := pc.trans (ite_eq_left rfl)
    have linked2 := linked.changes copied.changes fun q mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact write
    have ex := (linked2 .delete).2
    replace linked2 := (linked2 .delete).1
    simp only [Code.base, Code.image] at linked2 ex
    have field2 := (copied.changes.read (.single gap)).trans field
    have sign := Counts.signed bound
    dsimp only at *
    suffices last : CheckedArrives p ⟨delete + 622, r2, heap⟩ (fun t => t.pc = delete + 624 ∧
        t.mem = heap ∧ t.regs 18 = word total ∧ ∀ j ∈ [2, 3, 4, 19, 24], t.regs j = r2 j) by
      obtain ⟨t, path2, pc, mem, size, kept2⟩ := last
      exact ⟨t, path.trans path2, pc, mem ▸ copied, size, fun j mem =>
        (kept2 j mem).trans (kept j (by simp at mem ⊢; omega))⟩
    rv_steps 1 linked2 ex room [(kept 2 (by simp)).trans top, field2, sign] 624
    exact ⟨_, .refl, rfl, rfl, by simp [put_apply], by simp [put_apply]⟩
  intro i bound
  induction i with
  | zero =>
    exact ⟨_, .refl, (ite_eq_right (by omega)).symm, .start, by simp [r8, word],
      by simp [r20, word], fun _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨⟨c, r2, heap⟩, path, pc, copied, s8, s20, kept⟩ := ih (by omega)
    obtain rfl : c = delete + 606 := pc.trans (ite_eq_right (by omega))
    obtain ⟨t, step, pc', ⟨v, value, mem⟩, s8, s20, kept'⟩ :=
      tailStep (linked.changes copied.changes fun q mem => by
        obtain rfl := List.mem_singleton.mp mem
        exact write) s8 s20 ((kept 9 (by simp)).trans r9) (by omega) small read write
    refine ⟨t, path.trans step, pc', ?_, s8, s20, fun j mem => (kept' j mem).trans (kept j mem)⟩
    rw [mem]
    exact copied.step (by omega) (by omega) apart v value

end BtcLean.Impl.ISA.RV64.CoreSpend
