import BtcLean.Impl.ISA.ByteCopy
import BtcLean.Impl.ISA.HeapPoke
import BtcLean.Impl.ISA.RV64.CoreCounts
import BtcLean.Impl.ISA.RV64.CoreHelperFrame
import BtcLean.Impl.ISA.RV64.CoreLinked
import BtcLean.Impl.ISA.RV64.CorePushCopy
import BtcLean.Impl.ISA.RV64.CoreWalk

/-!
  # The byte loop of RV64 EvalChecksig

  The helper copies the script code into its own object. The bytes go to
  the object itself or to the block that malloc has returned.

  Checked claims:
  * The size field has the length, biased by 29 for a block.
  * The loop copies every byte in order and leaves at +366.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp src dst : Word} {s n i : Nat}

/-- The registers that the copy keeps. -/
def helperCopyKept : List Nat := [2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23]

/-- A short script goes to the object itself. -/
theorem copyInline (linked : Linked p m) (top : r 2 = sp) :
    CheckedArrives p ⟨helperEntry + 572, r, m⟩ (fun t => t.pc = helperEntry + 340 ∧
      t.regs 6 = sp + 56#64 ∧ (∀ j ∈ 12 :: 24 :: 25 :: 27 :: helperCopyKept, t.regs j = r j) ∧
      t.mem = m) := by
  have ex := (linked .helper).2
  replace linked := (linked .helper).1
  simp only [Code.base, Code.image] at linked ex
  rv_block linked 340
  rv_norm [top]
  exact ⟨_, .refl, rfl, rfl, by simp [helperCopyKept, put_apply], rfl⟩

/-- A long script goes to the block that malloc has returned. -/
theorem copyResume (linked : Linked p m) (room : Room p 65536 240 0 sp) (top : r 2 = sp)
    (block : r 10 = dst) (nonzero : dst ≠ 0) (spill : readLE m (sp + 8#64) 8 = src)
    (size : r 25 = word n) (wide : r 26 = 28#64) (long : 28 < n) (small : n < 2 ^ 30) :
    CheckedArrives p ⟨helperEntry + 322, r, m⟩ (fun t => t.pc = helperEntry + 340 ∧
      t.regs 6 = dst ∧ t.regs 12 = src ∧ t.regs 25 = word (n + 29) ∧
      (∀ j ∈ 24 :: 27 :: helperCopyKept, t.regs j = r j) ∧
      t.mem = storeLE 8 (storeLE 4 m (sp + 64#64) (word n)) (sp + 56#64) dst) := by
  have ex := (linked .helper).2
  replace linked := (linked .helper).1
  simp only [Code.base, Code.image] at linked ex
  have some : (dst == 0#64) = false := by simpa using nonzero
  have sum : word n + 29#64 = word (n + 29) := X86.Counts.add n 29
  have sign := X86.Counts.signed (n := n + 29) (by omega)
  have value : (word (n + 29)).toNat = n + 29 := X86.Counts.value (by omega)
  have wide2 : decide (n + 29 ≤ 28) = false := by simp
  rv_steps 4 linked ex room [top, block, some, spill, size, sum, sign, value, wide, wide2] 340
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, by simp [helperCopyKept, put_apply], rfl⟩

/-- The size field is stored and the loop is entered unless the script is
empty. -/
theorem copyCount (linked : Linked p m) (room : Room p 65536 240 0 sp) (top : r 2 = sp)
    (place : r 6 = dst) (first : r 12 = src) (count : r 24 = word n) (last : r 27 = src + word n)
    (small : n < 2 ^ 32) :
    CheckedArrives p ⟨helperEntry + 340, r, m⟩ (fun t =>
      t.pc = (if n = 0 then helperEntry + 366 else helperEntry + 350) ∧
      t.regs 14 = dst + word n ∧ (∀ j ∈ 6 :: 12 :: helperCopyKept, t.regs j = r j) ∧
      t.mem = storeLE 4 m (sp + 84#64) (r 25)) := by
  have ex := (linked .helper).2
  replace linked := (linked .helper).1
  simp only [Code.base, Code.image] at linked ex
  have none : (src + word n == src) = decide (n = 0) := by
    have := same_place src (i := n) (j := 0) (by omega) (by decide)
    rwa [show src + word 0 = src from BitVec.add_zero _] at this
  rv_steps 2 linked ex room [top, place, first, count, last, none]
  exact ⟨_, .refl, by simp only [decide_eq_true_eq], rfl,
    by simp [helperCopyKept, put_apply], rfl⟩

/-- One byte is copied. -/
private theorem copyStep (linked : Linked p heap) (r12 : r 12 = src + word i)
    (r6 : r 6 = dst + word i) (r14 : r 14 = dst + word n) (lt : i < n) (small : n < 2 ^ 32)
    (read : Span p.readable src n) (write : Span p.writable dst n) :
    CheckedArrives p ⟨helperEntry + 350, r, heap⟩ (fun t =>
      t.pc = (if i + 1 = n then helperEntry + 366 else helperEntry + 350) ∧
      (∃ v : Word, v.truncate 8 = heap (src + word i) ∧
        t.mem = storeLE 1 heap (dst + word i) v) ∧
      t.regs 12 = src + word (i + 1) ∧ t.regs 6 = dst + word (i + 1) ∧
      ∀ j ∈ 14 :: helperCopyKept, t.regs j = r j) := by
  have ex := (linked .helper).2
  replace linked := (linked .helper).1
  simp only [Code.base, Code.image] at linked ex
  have next : word i + 1#64 = word (i + 1) := X86.Counts.add i 1
  have rd : DataAccess p.readable (src + word i) 1 :=
    ⟨Nat.mod_one _, read.field i 1 (by omega)⟩
  have back : word (i + 1) + 18446744073709551615#64 = word i := by
    rw [← next, BitVec.add_assoc]; exact BitVec.add_zero _
  have wr : DataAccess p.writable (dst + word i) 1 :=
    ⟨Nat.mod_one _, write.field i 1 (by omega)⟩
  rv_block linked
  rv_norm [r12, r6, next, back]
  refine ⟨rd, store_next linked ex wr fun linked => ?_⟩
  rv_block linked
  rv_norm [r14, bne, same_place dst (i := i + 1) (j := n) (by omega) (by omega)]
  refine ⟨_, .refl, ?_, ⟨_, byte_low _, rfl⟩, rfl, rfl, by simp [helperCopyKept, put_apply]⟩
  by_cases h : i + 1 = n <;> simp [h]

/-- From +340 the helper reaches +366 with a complete copy. -/
theorem copyBytes (linked : Linked p m) (room : Room p 65536 240 0 sp) (top : r 2 = sp)
    (place : r 6 = dst) (first : r 12 = src) (count : r 24 = word n) (last : r 27 = src + word n)
    (size : r 25 = word s) (small : n < 2 ^ 32) (read : Span p.readable src n)
    (write : Span p.writable dst n) (apart : DisjointRead dst n src n) :
    CheckedArrives p ⟨helperEntry + 340, r, m⟩ (fun t => t.pc = helperEntry + 366 ∧
      ByteCopy (storeLE 4 m (sp + 84#64) (word s)) t.mem dst src n n ∧
      ∀ j ∈ helperCopyKept, t.regs j = r j) := by
  obtain ⟨⟨c, r2, m2⟩, path, pc, stop, kept, rfl⟩ :=
    copyCount linked room top place first count last small
  dsimp only at *
  rw [size] at path
  replace linked := linked.changes (storeLE_changes (n := 4) (m := m) (a := sp + 84#64)
    (v := word s)) fun q mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact room.own 84#64 4 (by decide)
  by_cases zero : n = 0
  · subst zero
    exact ⟨_, path, pc, .start, fun j mem => kept j (by simp [mem])⟩
  rw [ite_eq_right zero] at pc
  subst pc
  suffices ∀ i ≤ n, ∃ t, CheckedTrace p ⟨helperEntry + 350, r2,
    storeLE 4 m (sp + 84#64) (word s)⟩ t ∧
      t.pc = (if i = n then helperEntry + 366 else helperEntry + 350) ∧
      ByteCopy (storeLE 4 m (sp + 84#64) (word s)) t.mem dst src n i ∧
      t.regs 12 = src + word i ∧ t.regs 6 = dst + word i ∧
      ∀ j ∈ 14 :: helperCopyKept, t.regs j = r2 j by
    obtain ⟨t, path2, pc, copied, -, -, kept2⟩ := this n le_rfl
    exact ⟨t, path.trans path2, pc.trans (ite_eq_left rfl), copied, fun j mem =>
      (kept2 j (by simp [mem])).trans (kept j (by simp [mem]))⟩
  intro i bound
  induction i with
  | zero =>
    exact ⟨_, .refl, (ite_eq_right (by omega)).symm, .start,
      by simp [kept 12 (by simp), first, word], by simp [kept 6 (by simp), place, word],
      fun _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨⟨c, r3, heap⟩, path, pc, copied, s12, s6, kept⟩ := ih (by omega)
    obtain rfl : c = helperEntry + 350 := pc.trans (ite_eq_right (by omega))
    obtain ⟨t, step, pc', ⟨v, value, mem⟩, s12, s6, kept'⟩ :=
      copyStep (linked.changes copied.changes fun q mem => by
        obtain rfl := List.mem_singleton.mp mem
        exact write) s12 s6 ((kept 14 (by simp)).trans stop) (by omega) small read write
    refine ⟨t, path.trans step, pc', ?_, s12, s6, fun j mem => (kept' j mem).trans (kept j mem)⟩
    rw [mem]
    exact copied.step (by omega) (by omega) apart v value

end BtcLean.Impl.ISA.RV64.CoreSpend
