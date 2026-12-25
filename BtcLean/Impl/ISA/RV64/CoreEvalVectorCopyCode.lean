import BtcLean.Impl.ISA.RV64.CoreEvalHelperPush
import BtcLean.Impl.ISA.RV64.CoreEvalPushSite

/-!
  # The copy constructor of a byte vector on RV64

  OP_TUCK calls the function with a vector in its frame. The new vector is in
  the frame as well.

  Checked claims:
  * `copyEnter`, `copyHold`, `copyFew`, `copyBack` and `copyLeave`: the steps
    between the storage calls. The function restores the registers of the
    handler.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State DisjointRead readLE storeLE put put_apply)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)
open X86 (Slots)
open X86.StackReads (foreign)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {cell back guard sp ptr b : Word} {r g : Nat → Word}
  {len : Nat}

/-- The ranges that the function changes before it asks for a block. -/
def copySlots : List (Word × Nat) := [(872#64, 24), (18446744073709551560#64, 56)]

/-- The words that the epilogue reads. -/
def copySaved (g : Nat → Word) (guard back : Word) : List (Word × Word) :=
  [(18446744073709551560#64, guard), (18446744073709551576#64, g 19),
    (18446744073709551584#64, g 18), (18446744073709551592#64, g 9),
    (18446744073709551600#64, g 8), (18446744073709551608#64, back)]

/-- The registers of the function. X8 has the address of the new vector. -/
def copyLive (g : Nat → Word) (sp cell : Word) : List (Nat × Word) :=
  [(2, sp + 18446744073709551552#64), (3, g 3), (4, g 4), (8, sp + 872#64), (19, cell), (20, g 20),
    (21, g 21), (22, g 22), (23, g 23), (24, g 24), (25, g 25), (26, g 26), (27, g 27)]

/-- The function saves the registers, clears the new vector and asks for a
block. -/
theorem copyEnter (helpers : StackHelpers p m) (room' : Room p 65776 1744 0 sp)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 65776) 67520 cell guard)
    (top : r 2 = sp) (dst : r 10 = sp + 872#64) (src : r 11 = sp + 720#64) (link : r 1 = back)
    (begin_ : readLE m (sp + 720#64) 8 = ptr) (end_ : readLE m (sp + 728#64) 8 = ptr + word len)
    (short : len ≤ 520) :
    CheckedArrives p ⟨coreRV64VectorCopyBase, r, m⟩ (fun t =>
      Changes (spots sp copySlots) m t.mem ∧ Slots t.mem sp (copySaved r guard back) ∧
      Regs ((9, sp + 720#64) :: (18, word len) :: copyLive r sp cell) t.regs ∧
      if len = 0 then t.pc = coreRV64VectorCopyBase + 72 ∧ t.regs 15 = 0
      else t.pc = HeapService.new.base ∧ t.regs 1 = coreRV64VectorCopyBase + 70 ∧
        t.regs 10 = word len) := by
  have linked := (helpers .copy).1
  have ex := (helpers .copy).2
  simp only [Helper.base, Helper.image] at linked ex
  rw [show coreRV64VectorCopyBase = coreRV64VectorCopyBase + 0 by decide]
  have g1 := seen.slotRead
  have g2 := seen.read
  have place : coreRV64VectorCopyBase + 12522984#64 = guardSlot := by decide
  by_cases none : len = 0
  · have same : (ptr + word len == ptr) = true := by simp [none, word]
    rv_steps 11 linked ex room' [top, place, dst, src, begin_, end_, link, seen.slot, seen.value,
      foreign seen.slotGap, foreign seen.gap, X86.Counts.distance, same]
    refine ⟨_, .refl, by rv_spots, by
      simp only [Slots, copySaved, List.forall_mem_cons]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> rv_norm [link], ?_, ?_⟩
    · simp [Regs, copyLive, put_apply, none]
    · rw [ite_eq_left none]
      exact ⟨rfl, rfl⟩
  · have same : (ptr + word len == ptr) = false := X86.Counts.differ ptr (by omega) (by omega)
    have minus := signedMinus (n := len) (by omega)
    rv_steps 12 linked ex room' [top, place, dst, src, begin_, end_, link, seen.slot, seen.value,
      foreign seen.slotGap, foreign seen.gap, X86.Counts.distance, same, minus]
    refine ⟨_, .refl, by rv_spots, by
      simp only [Slots, copySaved, List.forall_mem_cons]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> rv_norm [link], ?_, ?_⟩
    · simp [Regs, copyLive, put_apply]
    · rw [ite_eq_right none]
      exact ⟨by dsimp only [HeapService.base]; decide, rfl, rfl⟩

/-- The new block goes to X15. -/
theorem copyTaken (helpers : StackHelpers p m) :
    CheckedArrives p ⟨coreRV64VectorCopyBase + 70, r, m⟩ (fun t =>
      t = ⟨coreRV64VectorCopyBase + 72, put r 15 (r 10), m⟩) := by
  have linked := (helpers .copy).1
  have ex := (helpers .copy).2
  simp only [Helper.base, Helper.image] at linked ex
  rv_steps 1 linked ex linked [helpers] 72
  exact ⟨_, .refl, rfl⟩

/-- The new vector names the block, and the size decides about the copy. -/
theorem copyHold (helpers : StackHelpers p m) (room' : Room p 65776 1744 0 sp)
    (hold : Regs ((15, b) :: (9, sp + 720#64) :: (18, word len) :: copyLive g sp cell) r)
    (begin_ : readLE m (sp + 720#64) 8 = ptr) (end_ : readLE m (sp + 728#64) 8 = ptr + word len)
    (short : len ≤ 520) :
    CheckedArrives p ⟨coreRV64VectorCopyBase + 72, r, m⟩ (fun t =>
      t.mem = placed m (sp + 872#64) b len ∧ Regs (copyLive g sp cell) t.regs ∧
      if len ≤ 1 then t.pc = coreRV64VectorCopyBase + 142 ∧
        Regs [(11, ptr), (12, word len), (14, 1#64), (15, b)] t.regs
      else t.pc = HeapService.move.base ∧ t.regs 1 = coreRV64VectorCopyBase + 102 ∧
        t.regs 9 = word len ∧ t.regs 10 = b ∧ t.regs 11 = ptr ∧ t.regs 12 = word len) := by
  have linked := (helpers .copy).1
  have ex := (helpers .copy).2
  simp only [Helper.base, Helper.image] at linked ex
  simp only [Regs, copyLive, List.forall_mem_cons] at hold
  have upTo := signedUpTo (n := len) (k := 1) (by omega) (by decide)
  by_cases few : len ≤ 1
  · have yes : (len ≤ 1) = True := by simpa using few
    rv_steps 4 linked ex room' [hold, begin_, end_, X86.Counts.distance, upTo, yes,
      BitVec.add_comm (word len) b]
    refine ⟨_, .refl, by rv_norm [placed], by simp [Regs, copyLive, put_apply, hold], ?_⟩
    exact ⟨rfl, by simp [Regs, put_apply, hold]⟩
  · have no : (len ≤ 1) = False := by simpa using few
    rv_steps 5 linked ex room' [hold, begin_, end_, X86.Counts.distance, upTo, no,
      BitVec.add_comm (word len) b]
    refine ⟨_, .refl, by rv_norm [placed], by simp [Regs, copyLive, put_apply, hold], ?_⟩
    exact ⟨by dsimp only [HeapService.base]; decide, rfl, rfl, rfl, rfl, rfl⟩

/-- At most one byte is copied without a call. -/
theorem copyFew (helpers : StackHelpers p m) (hold : Regs (copyLive g sp cell) r)
    (regs : Regs [(11, ptr), (12, word len), (14, 1#64), (15, b)] r) (few : len ≤ 1)
    (access : len = 1 → DataAccess p.readable ptr 1 ∧ DataAccess p.writable b 1) :
    CheckedArrives p ⟨coreRV64VectorCopyBase + 142, r, m⟩ (fun t =>
      t.pc = coreRV64VectorCopyBase + 104 ∧ t.mem = copiedOne m b ptr len ∧
      Regs ((15, b) :: (9, word len) :: copyLive g sp cell) t.regs) := by
  have linked := (helpers .copy).1
  have ex := (helpers .copy).2
  simp only [Helper.base, Helper.image] at linked ex
  simp only [Regs, copyLive, List.forall_mem_cons] at hold regs
  by_cases one : len = 1
  · subst one
    obtain ⟨from_, into⟩ := access rfl
    rv_steps 3 linked ex linked [regs, bne, show (word 1 == 1#64) = true by decide]
    exact ⟨_, .refl, rfl, by simp [copiedOne],
      by simp [Regs, copyLive, put_apply, hold, regs, word]⟩
  · have no : (word len == 1#64) = false :=
      (X86.Counts.same (n := len) (k := 1) (by omega) (by decide)).trans (by simpa using one)
    rv_steps 1 linked ex linked [regs, bne, no]
    exact ⟨_, .refl, rfl, by simp [copiedOne, one],
      by simp [Regs, copyLive, put_apply, hold, regs]⟩

/-- The step after memmove. -/
theorem copyBack (helpers : StackHelpers p m)
    (hold : Regs ((9, word len) :: copyLive g sp cell) r) (block : r 10 = b) :
    CheckedArrives p ⟨coreRV64VectorCopyBase + 102, r, m⟩ (fun t =>
      t.pc = coreRV64VectorCopyBase + 104 ∧ t.mem = m ∧
      Regs ((15, b) :: (9, word len) :: copyLive g sp cell) t.regs) := by
  have linked := (helpers .copy).1
  have ex := (helpers .copy).2
  simp only [Helper.base, Helper.image] at linked ex
  simp only [Regs, copyLive, List.forall_mem_cons] at hold
  rv_steps 1 linked ex linked [block] 104
  exact ⟨_, .refl, rfl, rfl, by simp [Regs, copyLive, put_apply, hold]⟩

/-- The function stores the end of the contents and restores the registers. -/
theorem copyLeave (helpers : StackHelpers p m) (room' : Room p 65776 1744 0 sp)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 65776) 67520 cell guard)
    (hold : Regs ((15, b) :: (9, word len) :: copyLive g sp cell) r) (even : back.toNat % 2 = 0)
    (saves : Slots m sp (copySaved g guard back)) (top : g 2 = sp) :
    CheckedArrives p ⟨coreRV64VectorCopyBase + 104, r, m⟩ (fun t => t.pc = back ∧
      t.mem = storeLE 8 m (sp + 880#64) (b + word len) ∧ ∀ j ∈ 2 :: saved, t.regs j = g j) := by
  have linked := (helpers .copy).1
  have ex := (helpers .copy).2
  simp only [Helper.base, Helper.image] at linked ex
  simp only [Regs, copyLive, List.forall_mem_cons] at hold
  simp only [Slots, copySaved, List.forall_mem_cons] at saves
  obtain ⟨s0, s1, s2, s3, s4, s5, -⟩ := saves
  have g2 := seen.read
  rv_steps 3 linked ex room' [hold, s0, s1, s2, s3, s4, s5, seen.value, foreign seen.gap, bne,
    beq_self_eq_true]
  refine ⟨_, .refl, even_link even, rfl, ?_⟩
  simp [saved, put_apply, *]

end BtcLean.Impl.ISA.RV64.CoreEval
