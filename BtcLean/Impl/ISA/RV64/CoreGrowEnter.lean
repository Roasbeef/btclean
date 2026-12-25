import BtcLean.Impl.ISA.RV64.CoreCounts
import BtcLean.Impl.ISA.RV64.CoreGuard

/-!
  # The storage call of prevector::change_capacity on RV64

  Core grows a script object through one shared function. An inline
  object needs its first heap block. An external one resizes the block
  that it has.

  Checked claims:
  * An inline object calls malloc with the new capacity.
  * An external object calls realloc with its block and the new capacity.
  * The epilogue restores the caller's registers.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open StackBlock (spots)
open X86 (Counts.low Counts.value Counts.signed StackReads.foreign)

set_option maxRecDepth 65536

/-- The linked address of prevector::change_capacity. -/
abbrev grow : Word := coreRV64PrevectorChangeBase

variable {p : Permissions} {m : Memory} {r g : Nat → Word}
  {sp cell obj data back guard size : Word} {n c : Nat}

/-- The callee-saved registers in the body. The object, the two sizes, the
address of the guard and the new block replace S0 to S4. -/
def growLive (g : Nat → Word) (obj want size cell block : Word) : Nat → Word
  | 8 => obj
  | 9 => want
  | 18 => size
  | 19 => cell
  | 20 => block
  | j => g j

/-- The slots that the epilogue reads. -/
structure GrowSaved (m : Memory) (sp : Word) (g : Nat → Word) (guard back : Word) : Prop where
  /-- The stack guard. -/
  guard : readLE m (sp + 8#64) 8 = guard
  /-- S4. -/
  s4 : readLE m (sp + 16#64) 8 = g 20
  /-- S3. -/
  s3 : readLE m (sp + 24#64) 8 = g 19
  /-- S2. -/
  s2 : readLE m (sp + 32#64) 8 = g 18
  /-- S1. -/
  s1 : readLE m (sp + 40#64) 8 = g 9
  /-- S0. -/
  s0 : readLE m (sp + 48#64) 8 = g 8
  /-- The return address. -/
  back : readLE m (sp + 56#64) 8 = back

/-- The function calls malloc for an inline object. -/
theorem growInline (code : Linked p m) (room : Room p 4096 64 0 sp)
    (top : r 2 = sp + 64#64) (kept : ∀ j ∈ saved, r j = g j) (link : r 1 = back)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 4096) 4160 cell guard)
    (dst : r 10 = obj) (want : r 11 = word c) (large : 28 < c) (small : c < 2 ^ 31)
    (access : DataAccess p.readable (obj + 28#64) 4)
    (gap : DisjointRead (sp - BitVec.ofNat 64 4096) 4160 (obj + 28#64) 4)
    (field : readLE m (obj + 28#64) 4 = word n) (short : n ≤ 28) :
    CheckedArrives p ⟨grow + 0, r, m⟩ (fun t => ∃ heap,
      Calling sp (growLive g obj (word c) (word n) cell (g 20)) heap (HeapService.malloc).base
        (grow + 112) t ∧ t.regs 10 = word c ∧ Changes (spots sp [(8, 56)]) m heap ∧
      GrowSaved heap sp g guard back) := by
  have ex := (code .capacity).2
  replace code := (code .capacity).1
  simp only [Code.base, Code.image] at code ex
  have low := Counts.low (n := n) (by omega)
  have lowc := Counts.low (n := c) (by omega)
  have value := Counts.value (n := n) (by omega)
  have valuec := Counts.value (n := c) (by omega)
  have sign := Counts.signed (n := n) (by omega)
  have s1 := seen.slotRead
  have s2 := seen.read
  rw [saved_all] at kept
  have at_ : coreRV64PrevectorChangeBase + 11452010#64 = guardSlot := by decide
  rv_walk code ex room [top, at_, dst, want, field, low, lowc, value, valuec, sign, seen.slot,
    seen.value, StackReads.foreign seen.slotGap, StackReads.foreign seen.gap,
    StackReads.foreign gap, large, Nat.not_lt.mpr short, short, shifts (n := c) (by omega)]
  refine ⟨_, .refl, _, ⟨?_, rfl, rfl, rfl, ?_⟩, rfl, ?_, ?_⟩
  · dsimp only; decide
  · simp [saved, put_apply, growLive, kept]
  · rv_spots
  · constructor <;> dsimp only <;> rv_norm [kept, link]

/-- The function calls realloc for an external object. -/
theorem growExternal (code : Linked p m) (room : Room p 4096 64 0 sp)
    (top : r 2 = sp + 64#64) (kept : ∀ j ∈ saved, r j = g j) (link : r 1 = back)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 4096) 4160 cell guard)
    (dst : r 10 = obj) (want : r 11 = word c) (large : 28 < c) (small : c < 2 ^ 31)
    (access : DataAccess p.readable (obj + 28#64) 4) (access8 : DataAccess p.readable obj 8)
    (gap : DisjointRead (sp - BitVec.ofNat 64 4096) 4160 (obj + 28#64) 4)
    (gap8 : DisjointRead (sp - BitVec.ofNat 64 4096) 4160 obj 8)
    (field : readLE m (obj + 28#64) 4 = word n) (long : 28 < n) (limit : n < 2 ^ 31)
    (ptr : readLE m obj 8 = data) :
    CheckedArrives p ⟨grow + 0, r, m⟩ (fun t => ∃ heap,
      Calling sp (growLive g obj (word c) (word n) cell (g 20)) heap (HeapService.realloc).base
        (grow + 94) t ∧ t.regs 10 = data ∧ t.regs 11 = word c ∧
      Changes (spots sp [(8, 56)]) m heap ∧ GrowSaved heap sp g guard back) := by
  have ex := (code .capacity).2
  replace code := (code .capacity).1
  simp only [Code.base, Code.image] at code ex
  have low := Counts.low (n := n) (by omega)
  have lowc := Counts.low (n := c) (by omega)
  have value := Counts.value (n := n) (by omega)
  have valuec := Counts.value (n := c) (by omega)
  have sign := Counts.signed (n := n) (by omega)
  have s1 := seen.slotRead
  have s2 := seen.read
  rw [saved_all] at kept
  have at_ : coreRV64PrevectorChangeBase + 11452010#64 = guardSlot := by decide
  rv_walk code ex room [top, at_, dst, want, field, ptr, low, lowc, value, valuec, sign,
    seen.slot, seen.value, StackReads.foreign seen.slotGap, StackReads.foreign seen.gap,
    StackReads.foreign gap, StackReads.foreign gap8, large, Nat.not_le.mpr long,
    shifts (n := c) (by omega)]
  refine ⟨_, .refl, _, ⟨?_, rfl, rfl, rfl, ?_⟩, rfl, rfl, ?_, ?_⟩
  · dsimp only; decide
  · simp [saved, put_apply, growLive, kept]
  · rv_spots
  · constructor <;> dsimp only <;> rv_norm [kept, link]

/-- After malloc the function calls memcpy for the bytes of the object. -/
theorem growCopy (code : Linked p m) {want : Word} (top : r 2 = sp)
    (kept : ∀ j ∈ saved, r j = growLive g obj want (word n) cell (g 20) j)
    (short : n ≤ 28) (block : r 10 ≠ 0) :
    CheckedArrives p ⟨grow + 112, r, m⟩ (fun t =>
      Calling sp (growLive g obj want (word (n + 29)) cell (r 10)) m (HeapService.copy).base
        (grow + 134) t ∧ t.regs 10 = r 10 ∧ t.regs 11 = obj ∧ t.regs 12 = word n) := by
  have ex := (code .capacity).2
  replace code := (code .capacity).1
  simp only [Code.base, Code.image] at code ex
  rw [saved_all] at kept
  have sign := Counts.signed (n := n + 29) (by omega)
  have live : (r 10 == 0#64) = false := beq_eq_false_iff_ne.mpr block
  simp only [growLive] at kept
  repeat
    rv_block code
    try rv_norm [kept, live, shifts (n := n) (by omega), sign,
      show word n + 29#64 = word (n + 29) from X86.Counts.add n 29]
  refine ⟨_, .refl, ⟨?_, rfl, rfl, top, ?_⟩, rfl, rfl, rfl⟩
  · dsimp only; decide
  · simp [saved, put_apply, growLive, kept]

/-- The epilogue returns with the caller's registers. -/
theorem growLeave {want new : Word} (code : Linked p m) (room : Room p 4096 64 0 sp)
    (top : r 2 = sp) (kept : ∀ j ∈ saved, r j = growLive g obj want size cell new j)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 4096) 4160 cell guard)
    (saved_ : GrowSaved m sp g guard back) (even : back.toNat % 2 = 0) :
    CheckedArrives p ⟨grow + 46, r, m⟩ (fun t => t.pc = back ∧ t.regs 2 = sp + 64#64 ∧
      (∀ j ∈ saved, t.regs j = g j) ∧ t.mem = m) := by
  have ex := (code .capacity).2
  replace code := (code .capacity).1
  simp only [Code.base, Code.image] at code ex
  obtain ⟨g8, s16, s24, s32, s40, s48, s56⟩ := saved_
  have s2 := seen.read
  rw [saved_all] at kept
  simp only [growLive] at kept
  rv_walk code ex room [top, kept, g8, s16, s24, s32, s40, s48, s56, seen.value]
  exact ⟨_, .refl, even_link even, rfl, by simp [saved, put_apply, kept], rfl⟩

end BtcLean.Impl.ISA.RV64.CoreSpend
