import BtcLean.Impl.ISA.RV64.CoreInsertReady
import BtcLean.Impl.ISA.ScriptBlock

/-!
  # Finding room for one more script byte on RV64

  prevector::insert adds a byte at a given position. The signature check
  only ever inserts at the end. The function first decides whether the
  object has room and asks for half as much again if it has not.

  Checked claims:
  * With room left the code reaches the common insertion at +58.
  * A full object leads to one growth call with the new capacity.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open StackBlock (spots)
open X86 (Slots Counts.low Counts.value Counts.signed Counts.add Counts.distance
  StackReads.foreign)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r g : Nat → Word}
  {sp cell obj data back guard src : Word} {n c : Nat}

/-- The table entry of the stack guard, relative to the function. -/
theorem insertGuard : coreRV64PrevectorInsertBase + 9745388#64 = guardSlot := by decide

/-- The call that grows the object. -/
structure InsertGrow (m : Memory) (g : Nat → Word) (sp cell guard back obj src : Word) (n : Nat)
    (t : State) (heap : Memory) : Prop where
  /-- The call, with any value in S2. -/
  call : ∃ place, Calling sp (insertLive g obj src cell place n) heap grow (insert + 164) t
  /-- A0: the object. -/
  dst : t.regs 10 = obj
  /-- A1: the requested capacity. -/
  want : t.regs 11 = word (slack (n + 1))
  /-- The written slots. -/
  keep : Changes (spots sp [(8, 56)]) m heap
  /-- The saved words. -/
  saved : Slots heap sp (insertSaved g guard back)

/-- A short inline script has room. -/
theorem insertInline (code : Linked p m) (room : Room p 4160 64 0 sp)
    (top : r 2 = sp + 64#64) (kept : ∀ j ∈ saved, r j = g j) (link : r 1 = back)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 4160) 4224 cell guard)
    (dst : r 10 = obj) (at_ : r 11 = obj + word n) (byte : r 12 = src)
    (access : DataAccess p.readable (obj + 28#64) 4)
    (gap : DisjointRead (sp - BitVec.ofNat 64 4160) 4224 (obj + 28#64) 4)
    (field : readLE m (obj + 28#64) 4 = word n) (short : n < 28) :
    CheckedArrives p ⟨insert + 0, r, m⟩ (InsertReady m g sp cell guard back obj obj src n) := by
  have ex := (code .insert).2
  replace code := (code .insert).1
  simp only [Code.base, Code.image] at code ex
  have low := Counts.low (n := n) (by omega)
  have value := Counts.value (n := n) (by omega)
  have sign := Counts.signed (n := n) (by omega)
  have some : (word n == 28#64) = false := by
    have := X86.Counts.same (n := n) (k := 28) (by omega) (by decide)
    rw [show word 28 = 28#64 from rfl] at this
    rw [this]; simp; omega
  have s1 := seen.slotRead
  have s2 := seen.read
  rw [saved_all] at kept
  rv_steps 10 code ex room [top, insertGuard, dst, at_, byte, field, low, value, some, sign,
    seen.slot, seen.value, Counts.distance, StackReads.foreign seen.slotGap,
    StackReads.foreign seen.gap, StackReads.foreign gap, short, Nat.not_lt.mpr short.le] 58
  refine ⟨_, .refl, rfl, rfl, ?_, rfl, ?_, ?_⟩
  · simp [saved, put_apply, insertLive, kept]
  · rv_spots
  · simp only [Slots, insertSaved, List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> rv_norm [kept, link]

/-- An external script has room below its capacity. -/
theorem insertBlock (code : Linked p m) (room : Room p 4160 64 0 sp)
    (top : r 2 = sp + 64#64) (kept : ∀ j ∈ saved, r j = g j) (link : r 1 = back)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 4160) 4224 cell guard)
    (dst : r 10 = obj) (at_ : r 11 = data + word n) (byte : r 12 = src)
    (access : Span p.readable obj 32) (even : obj.toNat % 8 = 0)
    (gap : DisjointRead (sp - BitVec.ofNat 64 4160) 4224 obj 32)
    (block : ScriptBlock m obj data c n) (small : n < 2 ^ 30) :
    CheckedArrives p ⟨insert + 0, r, m⟩ (fun t =>
      n < c ∧ InsertReady m g sp cell guard back obj data src n t ∨
      n = c ∧ ∃ heap, InsertGrow m g sp cell guard back obj src n t heap) := by
  have ex := (code .insert).2
  replace code := (code .insert).1
  simp only [Code.base, Code.image] at code ex
  obtain ⟨field, ptr, cap, fits, cs⟩ := block
  have low := Counts.low (n := n + 29) (by omega)
  have low1 := Counts.low (n := c) (by omega)
  have low2 := Counts.low (n := n + 1) (by omega)
  have value := Counts.value (n := n + 29) (by omega)
  have value1 := Counts.value (n := c) (by omega)
  have value2 := Counts.value (n := n + 1) (by omega)
  have sign := Counts.signed (n := n + 29) (by omega)
  have sign1 := Counts.signed (n := c) (by omega)
  have sign2 := Counts.signed (n := n + 1) (by omega)
  have sign3 := Counts.signed (n := n) (by omega)
  have sign4 := Counts.signed (n := slack (n + 1)) (by unfold slack; omega)
  have sum : word ((n + 1) / 2) + word (n + 1) = word (slack (n + 1)) := Counts.add _ _
  have less : word (n + 29) + 18446744073709551588#64 = word (n + 1) := by
    rw [show n + 29 = n + 1 + 28 from rfl, ← Counts.add, BitVec.add_assoc]
    exact BitVec.add_zero _
  have less2 : word (n + 29) + 18446744073709551587#64 = word n := by
    rw [← Counts.add, BitVec.add_assoc]
    exact BitVec.add_zero _
  have a0 := first_access access even 8 (by decide) (by decide)
  have a8 := field_access access even 8#64 4 (by decide) (by decide)
  have a28 := field_access access even 28#64 4 (by decide) (by decide)
  have g0 : DisjointRead (sp - BitVec.ofNat 64 4160) 4224 obj 8 := fun i lt => gap i (by omega)
  have g8 := gap.field 8 4 (by decide)
  have g28 := gap.field 28 4 (by decide)
  have s1 := seen.slotRead
  have s2 := seen.read
  rw [saved_all] at kept
  rv_steps 9 code ex room [top, insertGuard, dst, at_, byte, field, ptr, cap, low, low1, low2,
    value, value1, value2, sign, sign1, sign2, sign3, less, seen.slot, seen.value,
    Counts.distance, StackReads.foreign seen.slotGap, StackReads.foreign seen.gap,
    StackReads.foreign g0, StackReads.foreign g8, StackReads.foreign g28,
    (by omega : 28 < n + 29)]
  by_cases full : c < n + 1
  · simp only [full, decide_true, ↓reduceIte]
    rv_walk code ex room [dst, half_word (n := n + 1) (by omega), sum, sign4]
    refine ⟨_, .refl, .inr ⟨by omega, _, ⟨data, ⟨?_, rfl, rfl, rfl, ?_⟩⟩, rfl, rfl, ?_, ?_⟩⟩
    · dsimp only; decide
    · simp [saved, put_apply, insertLive, kept]
    · rv_spots
    · simp only [Slots, insertSaved, List.forall_mem_cons]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> rv_norm [kept, link]
  · simp only [full, decide_false, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex room [less2, low, sign3] 58
    refine ⟨_, .refl, .inl ⟨by omega, rfl, rfl, ?_, rfl, ?_, ?_⟩⟩
    · simp [saved, put_apply, insertLive, kept]
    · rv_spots
    · simp only [Slots, insertSaved, List.forall_mem_cons]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> rv_norm [kept, link]

/-- An inline script of 28 bytes has no room. -/
theorem insertFull (code : Linked p m) (room : Room p 4160 64 0 sp)
    (top : r 2 = sp + 64#64) (kept : ∀ j ∈ saved, r j = g j) (link : r 1 = back)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 4160) 4224 cell guard)
    (dst : r 10 = obj) (at_ : r 11 = obj + word 28) (byte : r 12 = src)
    (access : DataAccess p.readable (obj + 28#64) 4)
    (gap : DisjointRead (sp - BitVec.ofNat 64 4160) 4224 (obj + 28#64) 4)
    (field : readLE m (obj + 28#64) 4 = word 28) :
    CheckedArrives p ⟨insert + 0, r, m⟩ (fun t => ∃ heap,
      InsertGrow m g sp cell guard back obj src 28 t heap) := by
  have ex := (code .insert).2
  replace code := (code .insert).1
  simp only [Code.base, Code.image] at code ex
  have sign := Counts.signed (n := 28) (by decide)
  have distance := Counts.distance obj 28
  have s1 := seen.slotRead
  have s2 := seen.read
  rw [show word 28 = 28#64 from rfl] at *
  rw [saved_all] at kept
  rv_walk code ex room [top, insertGuard, dst, at_, byte, field, sign, distance, seen.slot,
    seen.value, StackReads.foreign seen.slotGap, StackReads.foreign seen.gap,
    StackReads.foreign gap, beq_self_eq_true, Nat.lt_irrefl]
  refine ⟨_, .refl, _, ⟨g 18, ⟨?_, rfl, rfl, rfl, ?_⟩⟩, rfl, rfl, ?_, ?_⟩
  · dsimp only; decide
  · simp [saved, put_apply, insertLive, kept]
  · rv_spots
  · simp only [Slots, insertSaved, List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> rv_norm [kept, link]

end BtcLean.Impl.ISA.RV64.CoreSpend
