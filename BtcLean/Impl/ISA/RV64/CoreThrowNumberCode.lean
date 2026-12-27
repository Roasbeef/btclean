import BtcLean.Impl.ISA.HeapPoke
import BtcLean.Impl.ISA.RV64.CoreEvalHelperNumber
import BtcLean.Impl.ISA.RV64.CoreThrowTextCode

/-!
  # A number that is too long, in the constructor on RV64

  The constructor of `CScriptNum` compares the size of the element with the
  limit first. If the element is longer, it builds an exception object and
  throws it.

  Checked claims:
  * Each of the five calls on this path gets the right arguments. The saved
    registers of the caller stay in their slots.

  The stack pointer of the constructor is `q`. The caller's is `q + 80`.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open StackBlock (spots)
open X86 (StackReads.foreign Slots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {q vec ptr back cell guard obj : Word} {r g : Nat → Word}
  {n limit : Nat}

/-- The saved registers of the caller. -/
def throwSaved (g : Nat → Word) (back : Word) : List (Word × Word) :=
  [(48#64, g 18), (56#64, g 9), (64#64, g 8), (72#64, back)]

/-- The table entry of the stack guard, relative to the function. -/
private theorem numberGuard : coreRV64ReadNumberBase + 7531866#64 = guardSlot := by decide

/-- The size test fails, and the constructor asks for an exception object. -/
theorem numberLong (helpers : StackHelpers p m) (room : ThrowRoom p q)
    (seen : ThrowGuard p m q cell guard) (top : r 2 = q + 80#64) (link : r 1 = back)
    (from_ : r 11 = vec) (largest : r 13 = word limit) (access : Span p.readable vec 16)
    (level : vec.toNat % 8 = 0) (gap : DisjointRead (q - BitVec.ofNat 64 16384) 16464 vec 16)
    (first : readLE m vec 8 = ptr) (last : readLE m (vec + 8#64) 8 = ptr + word n)
    (long : limit < n) (short : n < 2 ^ 64) :
    CheckedArrives p ⟨coreRV64ReadNumberBase, r, m⟩ (fun t =>
      t.pc = ThrowService.allocate.base ∧ t.regs 1 = coreRV64ReadNumberBase + 290 ∧
      t.regs 2 = q ∧ t.regs 10 = 16 ∧ Changes (spots q [(40#64, 40)]) m t.mem ∧
      Slots t.mem q (throwSaved r back) ∧ ∀ j ∈ numberHeld, t.regs j = r j) := by
  have linked := (helpers .number).1
  have ex := (helpers .number).2
  simp only [Helper.base, Helper.image] at linked ex
  rw [show coreRV64ReadNumberBase = coreRV64ReadNumberBase + 0 by decide]
  have g1 := seen.slotRead
  have g2 := seen.read
  have a8 := field_access access level 8#64 8 (by decide) (by decide)
  have a0 := first_access access level 8 (by decide) (by decide)
  have g8 := gap.field 8 8 (by decide)
  have g0 : DisjointRead (q - BitVec.ofNat 64 16384) 16464 vec 8 := fun i lt => gap i (by omega)
  have more : decide ((word limit).toNat < (word n).toNat) = true := by
    rw [X86.Counts.value (n := n) short, X86.Counts.value (n := limit) (by omega)]
    exact decide_eq_true long
  rv_steps 7 linked ex room [top, link, from_, largest, numberGuard, seen.slot, seen.value, first,
    last, more, StackReads.foreign seen.slotGap, StackReads.foreign seen.gap,
    StackReads.foreign g8, StackReads.foreign g0, X86.Counts.distance]
  refine ⟨_, .refl, by dsimp only [ThrowService.base]; decide, rfl, rfl, rfl, by rv_spots, ?_,
    by simp [numberHeld, put_apply]⟩
  simp only [Slots, throwSaved, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, List.forall_mem_nil _⟩ <;> rv_norm [link]

/-- The text of the error goes to a string. -/
theorem numberMessage (helpers : StackHelpers p m) (top : r 2 = q) (block : r 10 = obj) :
    CheckedArrives p ⟨coreRV64ReadNumberBase + 290, r, m⟩ (fun t =>
      t.pc = coreRV64StringNewBase ∧ t.regs 1 = coreRV64ReadNumberBase + 314 ∧ t.mem = m ∧
      t.regs 10 = q + 8#64 ∧ t.regs 11 = coreRV64NumberTextBase ∧ t.regs 8 = q + 8#64 ∧
      t.regs 18 = obj ∧ ∀ j ∈ 2 :: numberHeld, t.regs j = r j) := by
  have linked := (helpers .number).1
  have ex := (helpers .number).2
  simp only [Helper.base, Helper.image] at linked ex
  rv_steps 1 linked ex linked [top, block]
  exact ⟨_, .refl, by dsimp only; decide, rfl, rfl, rfl,
    show coreRV64ReadNumberBase + 3924858#64 = coreRV64NumberTextBase by decide, rfl, rfl,
    by simp [numberHeld, put_apply]⟩

/-- The object gets its own copy of the text. -/
theorem numberDescribe (helpers : StackHelpers p m) (at_ : r 8 = q + 8#64) (block : r 18 = obj) :
    CheckedArrives p ⟨coreRV64ReadNumberBase + 314, r, m⟩ (fun t =>
      t.pc = ThrowService.describe.base ∧ t.regs 1 = coreRV64ReadNumberBase + 326 ∧ t.mem = m ∧
      t.regs 10 = obj ∧ t.regs 11 = q + 8#64 ∧
      ∀ j ∈ 2 :: 8 :: 18 :: numberHeld, t.regs j = r j) := by
  have linked := (helpers .number).1
  have ex := (helpers .number).2
  simp only [Helper.base, Helper.image] at linked ex
  rv_steps 1 linked ex linked [at_, block]
  exact ⟨_, .refl, by dsimp only [ThrowService.base]; decide, rfl, rfl, rfl, rfl,
    by simp [numberHeld, put_apply]⟩

/-- The object gets its method table, and the string is released. -/
theorem numberClass (helpers : StackHelpers p m) (at_ : r 8 = q + 8#64) (block : r 18 = obj)
    (write : DataAccess p.writable obj 8) :
    CheckedArrives p ⟨coreRV64ReadNumberBase + 326, r, m⟩ (fun t =>
      t.pc = coreRV64StringDisposeBase ∧ t.regs 1 = coreRV64ReadNumberBase + 242 ∧
      Changes [(obj, 8)] m t.mem ∧ readLE t.mem obj 8 = coreRV64NumberErrorTable ∧
      t.regs 10 = q + 8#64 ∧ ∀ j ∈ 2 :: 8 :: 18 :: numberHeld, t.regs j = r j) := by
  have linked := (helpers .number).1
  have ex := (helpers .number).2
  simp only [Helper.base, Helper.image] at linked ex
  rv_steps 3 linked ex linked [at_, block]
  exact ⟨_, .refl, by dsimp only; decide, rfl, storeLE_changes,
    (X86.StackReads.eight _ _ _).trans (by decide), rfl, by simp [numberHeld, put_apply]⟩

/-- The runtime gets the object and its class. -/
theorem numberRaise (helpers : StackHelpers p m) (block : r 18 = obj) :
    CheckedArrives p ⟨coreRV64ReadNumberBase + 242, r, m⟩ (fun t =>
      t.pc = ThrowService.raise.base ∧ t.regs 1 = coreRV64ReadNumberBase + 268 ∧ t.mem = m ∧
      t.regs 10 = obj ∧ t.regs 11 = coreRV64NumberErrorType ∧
      t.regs 12 = coreRV64NumberErrorEnd ∧
      ∀ j ∈ 2 :: 8 :: 18 :: numberHeld, t.regs j = r j) := by
  have linked := (helpers .number).1
  have ex := (helpers .number).2
  simp only [Helper.base, Helper.image] at linked ex
  rv_steps 1 linked ex linked [block]
  exact ⟨_, .refl, by dsimp only [ThrowService.base]; decide, rfl, rfl, rfl,
    show coreRV64ReadNumberBase + 7443322#64 = coreRV64NumberErrorType by decide,
    show coreRV64ReadNumberBase + 18446744073708981600#64 = coreRV64NumberErrorEnd by decide,
    by simp [numberHeld, put_apply]⟩

end BtcLean.Impl.ISA.RV64.CoreEval
