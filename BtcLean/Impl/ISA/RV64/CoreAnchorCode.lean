import BtcLean.Impl.ISA.RV64.CoreProgramEnterCode

/-!
  # The test for the pay-to-anchor program on RV64

  IsPayToAnchor looks at the version, the size and two bytes of a witness
  program. The result of a spend does not depend on its answer.

  Checked claims:
  * The result is zero or one.
  * The function writes only its own frame and restores the registers of its
    caller.
-/

namespace BtcLean.Impl.ISA.RV64.CoreWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {sp cell guard back obj ptr : Word} {n : Nat}

/-- The entry of IsPayToAnchor. -/
abbrev anchorEntry : Word := coreRV64IsPayToAnchorBase

/-- The table entry of the stack guard, relative to the function. -/
theorem anchorGuard : coreRV64IsPayToAnchorBase + 7018072#64 = guardSlot := by decide

/-- The epilogue. -/
private theorem anchorLeave (linked : Linked p m) (room : Room p 67696 800 0 sp)
    (top : r 2 = sp + 18446744073709551584#64) (r15 : r 15 = cell)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 67696) (67696 + 800) cell guard)
    (saved : readLE m (sp + 18446744073709551592#64) 8 = guard)
    (link : readLE m (sp + 18446744073709551608#64) 8 = back) (even : back.toNat % 2 = 0) :
    CheckedArrives p ⟨anchorEntry + 24, r, m⟩ fun t => t.pc = back ∧ t.regs 2 = sp ∧
      (∀ j ∈ CoreSha.saved, t.regs j = r j) ∧ t.regs 10 = r 14 ∧ t.mem = m := by
  have ex := (linked .anchor).2
  have code := (linked .anchor).1
  simp only [Code.base, Code.image] at code ex
  have s2 := seen.read
  rv_steps 2 code ex room [top, r15, saved, seen.value, link, bne, BitVec.xor_self,
    beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, .refl, even_link even, rfl, by simp [CoreSha.saved, put_apply], rfl, rfl⟩

/-- The memory after the prologue. -/
private def opened (m : Memory) (sp back guard : Word) : Memory :=
  storeLE 8 (storeLE 8 m (sp + 18446744073709551608#64) back) (sp + 18446744073709551592#64) guard

/-- It differs only in the frame. -/
private theorem opened_changes :
    Changes (spots sp [(18446744073709551592#64, 24)]) m (opened m sp back guard) :=
  X86.StackReads.spot (X86.StackReads.spot .refl _ (by decide)) _ (by decide)

/-- The return address is still there. -/
private theorem opened_link :
    readLE (opened m sp back guard) (sp + 18446744073709551608#64) 8 = back := by
  unfold opened
  rv_norm [BitVec.add_zero]

/-- With the answer in A4 the function returns. -/
private theorem anchorOut {g : Nat → Word} {heap : Memory} (linked : Linked p m) (room : Room p 67696 800 0 sp)
    (even : back.toNat % 2 = 0)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 67696) (67696 + 800) cell guard)
    (g2 : g 2 = sp + 18446744073709551584#64) (g15 : g 15 = cell)
    (kept : ∀ j ∈ CoreSha.saved, g j = r j) (value : g 14 = 0 ∨ g 14 = 1)
    (same : heap = opened m sp back guard) :
    CheckedArrives p ⟨anchorEntry + 24, g, heap⟩ fun t =>
      CallSite sp r back t ∧ (t.regs 10 = 0 ∨ t.regs 10 = 1) ∧
        Changes (spots sp [(18446744073709551592#64, 24)]) m t.mem := by
  subst same
  have own : ∀ q ∈ spots sp [(18446744073709551592#64, 24)], Part q
      (sp - BitVec.ofNat 64 67696, 67696 + 800) := programShape.slots (by decide)
  obtain ⟨t, path, pc, topT, regs, answer, mem⟩ := anchorLeave (r := g)
    (linked.changes opened_changes (room.spots (by decide))) room g2 g15
    (seen.step opened_changes own .refl) (X86.StackReads.eight ..) opened_link even
  exact ⟨t, path, ⟨pc, topT, fun j mem => (regs j mem).trans (kept j mem)⟩, answer ▸ value,
    mem ▸ opened_changes⟩

/-- The last test compares the second byte. -/
private theorem anchorFlag {g : Nat → Word} {heap : Memory} (linked : Linked p heap)
    (g12 : g 12 = ptr) (bytes : Span p.readable ptr 2) :
    CheckedArrives p ⟨anchorEntry + 64, g, heap⟩ fun t => t.pc = anchorEntry + 24 ∧
      (t.regs 14 = 0 ∨ t.regs 14 = 1) ∧ (∀ j, j ≠ 0 → j ≠ 14 → t.regs j = g j) ∧
      t.mem = heap := by
  have ex := (linked .anchor).2
  have code := (linked .anchor).1
  simp only [Code.base, Code.image] at code ex
  have b1 : DataAccess p.readable (ptr + 1#64) 1 :=
    ⟨by simp [Nat.mod_one], bytes.field 1 1 (by decide)⟩
  rv_steps 1 code ex linked [g12] 24
  generalize (readLE heap (ptr + 1#64) 1 + 18446744073709551501#64).toNat = k
  refine ⟨_, .refl, rfl, ?_, fun j _ other => by simp [put_apply, other], rfl⟩
  simp only [put_apply, OfNat.ofNat_ne_zero, ↓reduceIte]
  exact (ite_eq_or_eq ..).symm

/-- The test of a program of two bytes. -/
private theorem anchorBytes {g : Nat → Word} {heap : Memory} (linked : Linked p m)
    (room : Room p 67696 800 0 sp) (even : back.toNat % 2 = 0)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 67696) (67696 + 800) cell guard)
    (g2 : g 2 = sp + 18446744073709551584#64) (g15 : g 15 = cell) (g12 : g 12 = ptr)
    (kept : ∀ j ∈ CoreSha.saved, g j = r j) (value : g 14 = 0) (bytes : Span p.readable ptr 2)
    (same : heap = opened m sp back guard) :
    CheckedArrives p ⟨anchorEntry + 52, g, heap⟩ fun t =>
      CallSite sp r back t ∧ (t.regs 10 = 0 ∨ t.regs 10 = 1) ∧
        Changes (spots sp [(18446744073709551592#64, 24)]) m t.mem := by
  have whole := linked
  have mapped : Linked p heap := linked.changes (same ▸ opened_changes)
    (room.spots (by decide))
  have ex := (mapped .anchor).2
  have code := (mapped .anchor).1
  simp only [Code.base, Code.image] at code ex
  have b0 : DataAccess p.readable ptr 1 :=
    ⟨by simp [Nat.mod_one], BitVec.add_zero ptr ▸ bytes.field 0 1 (by decide)⟩
  rv_steps 1 code ex room [g12] 24
  split
  · exact anchorOut whole room even seen (by simpa [put_apply] using g2)
      (by simpa [put_apply] using g15) (fun j mem => by
        have : j ≠ 11 ∧ j ≠ 13 := by constructor <;> rintro rfl <;> simp [CoreSha.saved] at mem
        simpa [put_apply, this] using kept j mem) (.inl (by simpa [put_apply] using value)) same
  · obtain ⟨⟨pcT, gT, mT⟩, path, pc, value, regs, memT⟩ := anchorFlag (ptr := ptr)
      (g := put (put g 11 (readLE heap ptr 1)) 13 78#64) mapped (by simpa [put_apply] using g12)
      bytes
    dsimp only at *
    subst pc memT
    obtain ⟨t, path', done⟩ := anchorOut (r := r) (g := gT) whole room even seen
      ((regs 2 (by decide) (by decide)).trans (by simpa [put_apply] using g2))
      ((regs 15 (by decide) (by decide)).trans (by simpa [put_apply] using g15))
      (fun j mem => by
        have : j ≠ 11 ∧ j ≠ 13 ∧ j ≠ 14 ∧ j ≠ 0 := by
          refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp [CoreSha.saved] at mem
        rw [regs j this.2.2.2 this.2.2.1]
        simpa [put_apply, this] using kept j mem) value same
    exact ⟨t, path.trans path', done⟩

/-- The end of the program shows whether it has two bytes. -/
private theorem two_bytes (small : n < 2 ^ 32) :
    (ptr + (word n + 18446744073709551614#64) != ptr) = !decide (n = 2) := by
  rw [← X86.Counts.same (n := n) (k := 2) (by omega) (by decide)]
  change (ptr + (word n + 18446744073709551614#64) != ptr) = !(word n == 2#64)
  generalize word n = w
  bv_decide

/-- The function answers with zero or one. -/
theorem anchorTest (linked : Linked p m) (room : Room p 67696 800 0 sp) (top : r 2 = sp)
    (link : r 1 = back) (even : back.toNat % 2 = 0)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 67696) (67696 + 800) cell guard)
    (object : r 11 = obj) (read : Span p.readable obj 16) (aligned : obj.toNat % 8 = 0)
    (away : DisjointRead (sp - BitVec.ofNat 64 67696) (67696 + 800) obj 16)
    (first : readLE m obj 8 = ptr) (last : readLE m (obj + 8#64) 8 = ptr + word n)
    (small : n < 2 ^ 32) (bytes : Span p.readable ptr n) :
    CheckedArrives p ⟨anchorEntry, r, m⟩ fun t => CallSite sp r back t ∧
      (t.regs 10 = 0 ∨ t.regs 10 = 1) ∧
      Changes (spots sp [(18446744073709551592#64, 24)]) m t.mem := by
  have whole := linked
  have ex := (linked .anchor).2
  have code := (linked .anchor).1
  simp only [Code.base, Code.image] at code ex
  have s1 := seen.slotRead
  have s2 := seen.read
  have o0 := first_access read aligned 8 (by decide) (by decide)
  have o8 := field_access read aligned 8#64 8 (by decide) (by decide)
  have a0 : DisjointRead (sp - BitVec.ofNat 64 67696) (67696 + 800) obj 8 :=
    fun i lt => away i (by omega)
  have a8 := away.field 8 8 (by decide)
  rw [show anchorEntry = coreRV64IsPayToAnchorBase + 0 by decide]
  rv_steps 3 code ex room [top, link, anchorGuard, seen.slot, seen.value,
    X86.StackReads.foreign seen.slotGap, X86.StackReads.foreign seen.gap] 24
  cases one : r 10 == 1#64
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact anchorOut whole room even seen (by simp [put_apply]) (by simp [put_apply])
      (by simp [CoreSha.saved, put_apply]) (.inl rfl) rfl
  · simp only [↓reduceIte]
    rv_steps 1 code ex room [object, X86.StackReads.foreign a0, X86.StackReads.foreign a8, first,
      last, two_bytes small] 24
    by_cases size : n = 2
    · subst size
      simp only [decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact anchorBytes whole room even seen (by simp [put_apply]) (by simp [put_apply])
        (by simp [put_apply]) (by simp [CoreSha.saved, put_apply]) rfl bytes rfl
    · simp only [size, decide_false, Bool.not_false, ↓reduceIte]
      exact anchorOut whole room even seen (by simp [put_apply]) (by simp [put_apply])
        (by simp [CoreSha.saved, put_apply]) (.inl rfl) rfl

end BtcLean.Impl.ISA.RV64.CoreWitness
