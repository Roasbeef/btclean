import BtcLean.Impl.ISA.RV64.CoreEvalGrowCode
import BtcLean.Impl.ISA.RV64.CoreEvalMultiCounts
import BtcLean.Impl.ISA.RV64.CoreScriptHashSite
import BtcLean.Impl.ISA.RV64.CoreWitnessCode

/-!
  # The code that resizes the script stack on RV64

  VerifyScript keeps one element of the stack after a witness program. The
  stack has two elements at that point, so that exactly one is removed.

  Checked claims:
  * The code finds the last element and passes its block to operator delete,
    if it has one.
  * The new end of the stack is stored.
-/

namespace BtcLean.Impl.ISA.RV64.CoreWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Regs thirdAt third)
open CoreEval.Multi (quotient)
open CoreScriptHash (keepRegs headRegs)
open CoreSpend hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {sp vec out last ptr cell guard back : Word}
  {n cap : Nat} {r g : Nat → Word}

/-- The entry of the function. -/
abbrev resizeEntry : Word := coreRV64StackResizeBase

/-- The table entry of the stack guard, relative to the function. -/
theorem resizeGuard : resizeEntry + 7035638#64 = guardSlot := by decide

/-- The address of the inverse of three, relative to the function. -/
theorem resizeThird : resizeEntry + 2774310#64 = thirdAt := by decide

/-- What the prologue has saved. -/
def resizeSaved (guard back : Word) (g : Nat → Word) : List (Word × Nat × Word) :=
  [(8#64, 8, guard), (16#64, 8, g 24), (24#64, 8, g 23), (32#64, 8, g 22), (40#64, 8, g 21),
    (48#64, 8, g 20), (56#64, 8, g 19), (64#64, 8, g 18), (72#64, 8, g 9), (80#64, 8, g 8),
    (88#64, 8, back)]

/-- The registers that the epilogue needs. -/
def resizeLive (g : Nat → Word) (sp cell : Word) : List (Nat × Word) :=
  [(2, sp), (21, cell), (3, g 3), (4, g 4), (25, g 25), (26, g 26), (27, g 27)]

/-- The registers of the body. The last element starts at `last`. -/
def resizeRegs (g : Nat → Word) (sp vec last cell : Word) : List (Nat × Word) :=
  resizeLive g sp cell ++ [(9, last), (8, last + 24#64), (20, last), (18, vec)]

/-- The registers one by one. -/
theorem resizeRegs_all (h : Regs (resizeRegs g sp vec last cell) r) : r 2 = sp ∧ r 9 = last ∧
    r 8 = last + 24#64 ∧ r 20 = last ∧ r 18 = vec := by
  have := h
  simp only [Regs, resizeRegs, resizeLive, List.cons_append, List.nil_append,
    List.forall_mem_cons] at this
  tauto

/-- The prologue and the search for the last element. -/
theorem resizeEnter (linked : Linked p m) (room : Room p 4096 96 0 sp)
    (top : r 2 = sp + 96#64) (kept : ∀ j ∈ CoreSha.saved, r j = g j) (link : r 1 = back)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 4096) (4096 + 96) cell guard)
    (obj : r 10 = vec) (count : r 11 = word n) (small : n ≤ 4000000)
    (access : Span p.readable vec 16) (even : vec.toNat % 8 = 0)
    (gap : DisjointRead (sp - BitVec.ofNat 64 4096) (4096 + 96) vec 16)
    (first : readLE m vec 8 = out)
    (stop : readLE m (vec + 8#64) 8 = out + word (24 * (n + 1)))
    (ratio : readLE m thirdAt 8 = third) (ratioRead : DataAccess p.readable thirdAt 8)
    (ratioGap : DisjointRead (sp - BitVec.ofNat 64 4096) (4096 + 96) thirdAt 8) :
    CheckedArrives p ⟨resizeEntry, r, m⟩ fun t => t.pc = resizeEntry + 130 ∧
      Regs (resizeRegs g sp vec (out + word (24 * n)) cell) t.regs ∧
      Changes (spots sp [(0#64, 96)]) m t.mem ∧ Cells t.mem sp (resizeSaved guard back g) := by
  have ex := (linked .resize).2
  replace linked := (linked .resize).1
  simp only [Code.base, Code.image] at linked ex
  have a8 := field_access access even 8#64 8 (by decide) (by decide)
  have a0 := first_access access even 8 (by decide) (by decide)
  have g8 := gap.field 8 8 (by decide)
  have g0 : DisjointRead (sp - BitVec.ofNat 64 4096) (4096 + 96) vec 8 := fun i lt =>
    gap i (by omega)
  have s1 := seen.slotRead
  have s2 := seen.read
  rw [saved_all] at kept
  obtain ⟨k3, k4, k8, k9, k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ := kept
  have more : ¬ (word (n + 1)).toNat < (word n).toNat := by
    rw [X86.Counts.value (by omega), X86.Counts.value (by omega)]
    omega
  have less : (word n).toNat < (word (n + 1)).toNat := by
    rw [X86.Counts.value (by omega), X86.Counts.value (by omega)]
    omega
  have other : (out + word (24 * n) == out + word (24 * (n + 1))) = false := by
    rw [beq_eq_false_iff_ne]
    intro eq
    have := congrArg BitVec.toNat (add_left_cancel eq)
    rw [X86.Counts.value (by omega), X86.Counts.value (by omega)] at this
    omega
  rw [show resizeEntry = coreRV64StackResizeBase + 0 by decide]
  rv_steps 14 linked ex room [top, obj, count, link, first, stop, resizeGuard, resizeThird, ratio,
    seen.slot, seen.value, X86.StackReads.foreign seen.slotGap, X86.StackReads.foreign seen.gap,
    X86.StackReads.foreign ratioGap, X86.StackReads.foreign g8, X86.StackReads.foreign g0,
    X86.Counts.distance, quotient (show n + 1 ≤ 10000000 by omega), more, less, CoreEval.tripled,
    other, k8, k9, k18, k19, k20, k21, k22, k23, k24]
  rv_steps 1 linked ex room [] 130
  refine ⟨_, .refl, by dsimp only; decide, ?_, by rv_spots, ?_⟩
  · have next : out + word (24 * n) + 24#64 = out + word (24 * (n + 1)) := by
      rw [BitVec.add_assoc, show (24#64 : Word) = word 24 from rfl, X86.Counts.add]
      rfl
    simp [Regs, resizeRegs, resizeLive, put_apply, next, k3, k4, k25, k26, k27]
  · simp only [Cells, resizeSaved, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
      implies_true, and_true]
    rv_norm [and_self]

/-- The block of the last element goes to operator delete. -/
theorem resizeTest (linked : Linked p m)
    (hold : Regs (resizeRegs g sp vec last cell) r) (read : Span p.readable last 24)
    (even : last.toNat % 8 = 0) (first : readLE m last 8 = ptr)
    (stop : readLE m (last + 16#64) 8 = ptr + word cap) (null : cap = 0 ↔ ptr = 0) :
    CheckedArrives p ⟨resizeEntry + 130, r, m⟩ fun t =>
      Regs (resizeRegs g sp vec last cell) t.regs ∧ t.mem = m ∧
      if cap = 0 then t.pc = resizeEntry + 146
      else t.pc = (HeapService.delete).base ∧ t.regs 1 = resizeEntry + 146 ∧ t.regs 10 = ptr ∧
        t.regs 11 = word cap := by
  have ex := (linked .resize).2
  replace linked := (linked .resize).1
  simp only [Code.base, Code.image] at linked ex
  have r9 := (resizeRegs_all hold).2.1
  have low := first_access read even 8 (by decide) (by decide)
  have high := field_access read even 16#64 8 (by decide) (by decide)
  by_cases none : cap = 0
  · have test : (ptr == 0#64) = true := by simpa using null.mp none
    simp only [none, ↓reduceIte]
    rv_steps 1 linked ex linked [r9, first, test, ↓reduceIte]
    exact ⟨_, .refl, keepRegs hold (by simp [resizeRegs, resizeLive, put_apply]), rfl,
      by dsimp only⟩
  · have test : (ptr == 0#64) = false := by simpa using fun eq => none (null.mpr eq)
    simp only [none, ↓reduceIte]
    rv_steps 1 linked ex linked [r9, first, test, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 linked ex linked [r9, stop, X86.Counts.distance]
    exact ⟨_, .refl, keepRegs hold (by simp [resizeRegs, resizeLive, put_apply]), rfl,
      by dsimp only [HeapService.base]; decide, rfl, rfl, rfl⟩

/-- The last element was the only one to remove. The new end is stored and
the epilogue follows. -/
theorem resizeStore (linked : Linked p m) (hold : Regs (resizeRegs g sp vec last cell) r)
    (own : DataAccess p.writable (vec + 8#64) 8) :
    CheckedArrives p ⟨resizeEntry + 146, r, m⟩ fun t => t.pc = resizeEntry + 76 ∧
      Regs (resizeLive g sp cell) t.regs ∧ t.mem = storeLE 8 m (vec + 8#64) last := by
  have ex := (linked .resize).2
  replace linked := (linked .resize).1
  simp only [Code.base, Code.image] at linked ex
  obtain ⟨-, r9, r8, r20, r18⟩ := resizeRegs_all hold
  rv_steps 2 linked ex linked [r9, r8, r20, r18, bne, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  rv_steps 1 linked ex linked [] 76
  exact ⟨_, .refl, by dsimp only; decide,
    keepRegs (headRegs hold) (by simp [resizeLive, put_apply]), rfl⟩

/-- The epilogue. -/
theorem resizeLeave (linked : Linked p m) (room : Room p 4096 96 0 sp)
    (hold : Regs (resizeLive g sp cell) r)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 4096) (4096 + 96) cell guard)
    (cells : Cells m sp (resizeSaved guard back g)) (even : back.toNat % 2 = 0) :
    CheckedArrives p ⟨resizeEntry + 76, r, m⟩ fun t => CallSite (sp + 96#64) g back t ∧
      t.mem = m := by
  have ex := (linked .resize).2
  replace linked := (linked .resize).1
  simp only [Code.base, Code.image] at linked ex
  obtain ⟨r2, r21, r3, r4, r25, r26, r27⟩ : r 2 = sp ∧ r 21 = cell ∧ r 3 = g 3 ∧ r 4 = g 4 ∧
      r 25 = g 25 ∧ r 26 = g 26 ∧ r 27 = g 27 := by simpa [Regs, resizeLive] using hold
  have s2 := seen.read
  simp only [Cells, resizeSaved, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true] at cells
  obtain ⟨c0, c24, c23, c22, c21, c20, c19, c18, c9, c8, link⟩ := cells
  rv_steps 1 linked ex room [r2, r21, c0, seen.value, bne, BitVec.xor_self, beq_self_eq_true,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rv_steps 1 linked ex room [r2, c24, c23, c22, c21, c20, c19, c18, c9, c8, link]
  exact ⟨_, .refl, ⟨even_link even, rfl, by
    simp [CoreSha.saved, put_apply, r3, r4, r25, r26, r27]⟩, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreWitness
