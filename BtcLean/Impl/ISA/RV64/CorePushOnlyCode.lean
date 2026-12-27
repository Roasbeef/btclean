import BtcLean.Impl.ISA.Cells
import BtcLean.Impl.ISA.RV64.CoreEvalLinked
import BtcLean.Impl.ISA.RV64.CoreEvalTests
import BtcLean.Impl.ISA.RV64.CoreGuard
import BtcLean.Impl.ISA.RV64.CoreScriptHashObject
import BtcLean.Impl.ISA.RV64.CoreWalk

/-!
  # The code of IsPushOnly on RV64

  IsPushOnly finds the first byte of the script and jumps to a loop. The
  loop reads one token at a time with GetScriptOp. It stops with the value
  zero at a token that cannot be read or that is not a push, and with the
  value one at the end of the script.

  Checked claims:
  * The machine steps of both functions around the calls of the reader.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead put_apply)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Linked)
open CoreSha (saved)
open CoreSpend hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {sp cell guard back obj data : Word} {r g : Nat → Word}
  {n k : Nat}

/-- The entry of IsPushOnly. -/
abbrev pushEntry : Word := coreRV64IsPushOnlyBase

/-- The entry of the loop. -/
abbrev pushFrom : Word := coreRV64IsPushOnlyFromBase

/-- The table entry of the stack guard, relative to the first function. -/
theorem frontGuard : pushEntry + 7016870#64 = guardSlot := by decide

/-- The table entry of the stack guard, relative to the loop. -/
theorem fromGuard : pushFrom + 7017016#64 = guardSlot := by decide

/-- What the loop keeps on the stack. -/
def pushSaved (guard back : Word) (g : Nat → Word) : List (Word × Nat × Word) :=
  [(24#64, 8, guard), (40#64, 8, g 21), (48#64, 8, g 20), (56#64, 8, g 19), (64#64, 8, g 18),
    (72#64, 8, g 9), (80#64, 8, g 8), (88#64, 8, back)]

/-- The callee-saved registers that the loop does not use. -/
def pushRest : List Nat := [3, 4, 22, 23, 24, 25, 26, 27]

/-- The constants of the loop. -/
def PushRegs (sp cell obj : Word) (r : Nat → Word) : Prop :=
  r 2 = sp ∧ r 20 = cell ∧ r 21 = obj ∧ r 8 = 28 ∧ r 18 = sp + 20#64 ∧ r 9 = sp + 8#64 ∧
    r 19 = 96

/-- The first function finds the script bytes. -/
theorem pushFront (linked : Linked p m) (room : Room p 4000 96 0 sp)
    (top : r 2 = sp + 96#64) (arg : r 10 = obj) (link : r 1 = back)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 4000) (4000 + 96) cell guard)
    (own : Core.Storage m obj data n) (read : Span p.readable obj 32)
    (even : obj.toNat % 8 = 0) (small : n ≤ 1048576)
    (apart : DisjointRead (sp - BitVec.ofNat 64 4000) (4000 + 96) obj 32) :
    CheckedArrives p ⟨pushEntry, r, m⟩ fun t =>
      t.pc = pushFrom ∧ t.regs 2 = sp + 96#64 ∧ t.regs 1 = back ∧ t.regs 10 = obj ∧
      t.regs 11 = data ∧ (∀ j ∈ saved, t.regs j = r j) ∧
      Changes (spots sp [(64#64, 32)]) m t.mem := by
  have ex := (linked .pushOnly).2
  replace linked := (linked .pushOnly).1
  simp only [CoreEval.Code.base, CoreEval.Code.image] at linked ex
  have s1 := seen.slotRead
  have s2 := seen.read
  have r28 := field_access read even 28#64 4 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  have a0 : DisjointRead (sp - BitVec.ofNat 64 4000) (4000 + 96) obj 8 := by
    simpa using apart.field 0 8 (by decide)
  rcases own with ⟨size, short, rfl⟩ | ⟨size, ptr⟩
  · have size : readLE m (obj + 28#64) 4 = word n := size
    rv_steps 2 linked ex room [top, arg, link, frontGuard, seen.slot, seen.value, size,
      X86.Counts.signed (n := n) (by omega)]
    rv_steps 1 linked ex room [arg, X86.Counts.value (show n < 2 ^ 64 by omega),
      decide_eq_true short, ↓reduceIte]
    rv_steps 1 linked ex room [X86.StackReads.foreign seen.gap, seen.value, bne,
      BitVec.xor_self, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 linked ex room []
    exact ⟨_, .refl, by dsimp only; decide, rfl,
      by dsimp only; rv_norm [and_self]; rfl, by simpa [put_apply] using arg, rfl,
      by simp [saved, put_apply], by rv_spots⟩
  · have size : readLE m (obj + 28#64) 4 = word (n + 29) := size
    rv_steps 2 linked ex room [top, arg, link, frontGuard, seen.slot, seen.value, size,
      X86.Counts.signed (n := n + 29) (by omega)]
    rv_steps 1 linked ex room [arg, X86.Counts.value (show n + 29 < 2 ^ 64 by omega),
      decide_eq_false (show ¬n + 29 ≤ 28 by omega), Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 linked ex room [arg, X86.StackReads.foreign a0, ptr,
      X86.StackReads.foreign seen.gap, seen.value, bne, BitVec.xor_self, beq_self_eq_true,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 linked ex room []
    exact ⟨_, .refl, by dsimp only; decide, rfl,
      by dsimp only; rv_norm [and_self]; rfl, by simpa [put_apply] using arg, rfl,
      by simp [saved, put_apply], by rv_spots⟩

/-- The loop starts at the first byte. -/
theorem pushEnter (linked : Linked p m) (room : Room p 4000 96 0 sp)
    (top : r 2 = sp + 96#64) (arg : r 10 = obj) (link : r 1 = back) (begin_ : r 11 = data)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 4000) (4000 + 96) cell guard) :
    CheckedArrives p ⟨pushFrom, r, m⟩ fun t =>
      t.pc = pushFrom + 80 ∧ PushRegs sp cell obj t.regs ∧ (∀ j ∈ pushRest, t.regs j = r j) ∧
      Changes (spots sp [(8#64, 88)]) m t.mem ∧ readLE t.mem (sp + 8#64) 8 = data ∧
      Cells t.mem sp (pushSaved guard back r) := by
  have ex := (linked .pushOnlyFrom).2
  replace linked := (linked .pushOnlyFrom).1
  simp only [CoreEval.Code.base, CoreEval.Code.image] at linked ex
  have s1 := seen.slotRead
  have s2 := seen.read
  rv_steps 10 linked ex room [top, arg, begin_, link, fromGuard, seen.slot, seen.value,
    X86.StackReads.foreign seen.gap, X86.StackReads.foreign seen.slotGap]
  refine ⟨_, .refl, by dsimp only,
    by simp [PushRegs, put_apply],
    by simp [pushRest, put_apply], by rv_spots, by rv_norm [and_self], ?_⟩
  simp only [Cells, pushSaved, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  rv_norm [and_self]

/-- Two positions of the script compare like their offsets. -/
private theorem positions (fits : data.toNat + n < 2 ^ 64) (inside : k ≤ n) :
    ((data + word k).toNat < (data + word n).toNat) = (k < n) ∧
      ((data + word n).toNat ≤ (data + word k).toNat) = (n ≤ k) := by
  have one : (word k).toNat = k := X86.Counts.value (by omega)
  have two : (word n).toNat = n := X86.Counts.value (by omega)
  rw [BitVec.toNat_add, BitVec.toNat_add, one, two, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  exact ⟨propext (by omega), propext (by omega)⟩

/-- The script ends or its next token is read. -/
theorem pushHead (linked : Linked p m) (room : Room p 4000 96 0 sp)
    (regs : PushRegs sp cell obj r) (own : Core.Storage m obj data n)
    (read : Span p.readable obj 32) (even : obj.toNat % 8 = 0) (small : n ≤ 1048576)
    (inside : k ≤ n) (fits : data.toNat + n < 2 ^ 64)
    (cursor : readLE m (sp + 8#64) 8 = data + word k) :
    CheckedArrives p ⟨pushFrom + 80, r, m⟩ fun t =>
      (∀ j ∈ 2 :: saved, t.regs j = r j) ∧ t.mem = m ∧
      if k = n then t.pc = pushFrom + 104 ∧ t.regs 10 = 1
      else t.pc = coreRV64GetOpBase ∧ t.regs 1 = pushFrom + 72 ∧ t.regs 10 = sp + 8#64 ∧
        t.regs 12 = sp + 20#64 ∧ t.regs 13 = 0 ∧ t.regs 11 = data + word n := by
  have ex := (linked .pushOnlyFrom).2
  replace linked := (linked .pushOnlyFrom).1
  simp only [CoreEval.Code.base, CoreEval.Code.image] at linked ex
  obtain ⟨r2, r20, r21, r8, r18, r9, r19⟩ := regs
  have r28 := field_access read even 28#64 4 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  obtain ⟨test, test'⟩ := positions fits inside
  rcases own with ⟨size, short, rfl⟩ | ⟨size, ptr⟩
  · have size : readLE m (obj + 28#64) 4 = word n := size
    rv_steps 1 linked ex room [r2, r21, r8, cursor, size, X86.Counts.signed (n := n) (by omega),
      X86.Counts.value (show n < 2 ^ 64 by omega), decide_eq_true short, ↓reduceIte]
    rv_steps 1 linked ex room [r21, shifts (n := n) (by omega), test']
    by_cases last : k = n
    · simp only [last, Nat.le_refl, decide_true, ↓reduceIte]
      rv_steps 1 linked ex room [] 104
      exact ⟨_, .refl, by simp [saved, put_apply], rfl, rfl, rfl⟩
    · simp only [last, show ¬n ≤ k by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
      rv_steps 1 linked ex room [r18, r9]
      exact ⟨_, .refl, by simp [saved, put_apply], rfl, by dsimp only; decide, rfl, rfl, rfl,
        rfl, rfl⟩
  · have size : readLE m (obj + 28#64) 4 = word (n + 29) := size
    rv_steps 1 linked ex room [r2, r21, r8, cursor, size,
      X86.Counts.signed (n := n + 29) (by omega),
      X86.Counts.value (show n + 29 < 2 ^ 64 by omega),
      decide_eq_false (show ¬n + 29 ≤ 28 by omega), Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 linked ex room [r21, ptr, X86.Counts.unbias,
      X86.Counts.signed (n := n) (by omega), test]
    by_cases last : k = n
    · simp only [last, Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte]
      rv_steps 1 linked ex room [] 104
      exact ⟨_, .refl, by simp [saved, put_apply], rfl, rfl, rfl⟩
    · simp only [last, show k < n by omega, decide_true, ↓reduceIte]
      rv_steps 1 linked ex room [r18, r9]
      exact ⟨_, .refl, by simp [saved, put_apply], rfl, by dsimp only; decide, rfl, rfl, rfl,
        rfl, rfl⟩

/-- The result of the reader is tested. -/
theorem pushRead (linked : Linked p m) (room : Room p 4000 96 0 sp)
    (regs : PushRegs sp cell obj r) {op : Nat} (byte : op < 256) (got : r 10 = 0 ∨ r 10 = 1)
    (code : readLE m (sp + 20#64) 4 = word op) :
    CheckedArrives p ⟨pushFrom + 72, r, m⟩ fun t =>
      t.mem = m ∧ (∀ j ∈ 2 :: saved, t.regs j = r j) ∧
      if r 10 = 1 ∧ op ≤ 0x60 then t.pc = pushFrom + 80
      else t.pc = pushFrom + 104 ∧ t.regs 10 = 0 := by
  have ex := (linked .pushOnlyFrom).2
  replace linked := (linked .pushOnlyFrom).1
  simp only [CoreEval.Code.base, CoreEval.Code.image] at linked ex
  obtain ⟨r2, r20, r21, r8, r18, r9, r19⟩ := regs
  rcases got with zero | one
  · rv_steps 1 linked ex room [zero, beq_self_eq_true, ↓reduceIte]
    exact ⟨_, .refl, rfl, by simp [saved], by
      rw [ite_eq_right (fun h => absurd h.1 (by decide))]
      exact ⟨rfl, zero⟩⟩
  · have one' : r 10 = 1#64 := one
    have test : (1#64 == 0#64) = false := by decide
    rv_steps 1 linked ex room [one', test, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 linked ex room [r2, code, r19, X86.Counts.signed (n := op) (by omega),
      CoreEval.signedOver (n := op) (k := 96) (by omega) (by omega)]
    by_cases large : 96 < op
    · simp only [large, decide_true, ↓reduceIte]
      rv_steps 1 linked ex room [] 104
      exact ⟨_, .refl, rfl, by simp [saved, put_apply], by
        rw [ite_eq_right (fun h => absurd h (by omega))]
        exact ⟨rfl, rfl⟩⟩
    · simp only [large, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, .refl, rfl, by simp [saved, put_apply], by
        rw [ite_eq_left (by omega)]⟩

/-- The common exit. -/
theorem pushDone (linked : Linked p m) (room : Room p 4000 96 0 sp)
    (regs : PushRegs sp cell obj r)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 4000) (4000 + 96) cell guard)
    (even : back.toNat % 2 = 0) (kept : Cells m sp (pushSaved guard back g))
    (rest : ∀ j ∈ pushRest, r j = g j) :
    CheckedArrives p ⟨pushFrom + 104, r, m⟩ fun t =>
      CallSite (sp + 96#64) g back t ∧ t.regs 10 = r 10 ∧ t.mem = m := by
  have ex := (linked .pushOnlyFrom).2
  replace linked := (linked .pushOnlyFrom).1
  simp only [CoreEval.Code.base, CoreEval.Code.image] at linked ex
  obtain ⟨r2, r20, r21, r8, r18, r9, r19⟩ := regs
  have s2 := seen.read
  simp only [Cells, pushSaved, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true] at kept
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := kept
  rv_steps 1 linked ex room [r2, r20, c0, seen.value, bne, BitVec.xor_self, beq_self_eq_true,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rv_steps 1 linked ex room [r2, c1, c2, c3, c4, c5, c6, c7]
  simp only [pushRest, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at rest
  exact ⟨_, .refl, ⟨even_link even, rfl, by simp [saved, put_apply, rest]⟩, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreScriptHash
