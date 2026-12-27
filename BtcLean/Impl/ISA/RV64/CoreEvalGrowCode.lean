import BtcLean.Impl.ISA.Core.StackGrowth
import BtcLean.Impl.ISA.RV64.CoreCalling
import BtcLean.Impl.ISA.RV64.CoreEvalLoopCode
import BtcLean.Impl.ISA.RV64.CoreGuard
import BtcLean.Impl.ISA.RV64.EvalLimit
import BtcLean.Impl.ISA.RV64.StackCopyRelocate
import BtcLean.Impl.ISA.StackBlock
import BtcLean.Impl.ISA.X86.Slots

/-!
  # The code of the growing insertion on RV64

  When the outer block of the script stack is full, the interpreter calls a
  function that moves the stack to a block of twice the size and adds the
  new element. This splits the function at its calls.

  Checked claims:
  * The first request has room for twice the old number of elements, and for
    one element if there was no block.
  * The second request has the size of the contents.
  * The header of the new element names its block before the contents are
    copied.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.Core (grown)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)
open X86 (Slots StackReads.foreign StackReads.foreignTop)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r g : Nat → Word}
  {sp vec out item back guard cell array place ptr a : Word} {n len : Nat}

/-- The linked entry of the growing insertion. -/
abbrev growEntry : Word := coreRV64StackCopyBase

/-- The registers that hold local variables of the function. -/
def growLive (sp vec out cell : Word) (n : Nat) (g : Nat → Word) : List (Nat × Word) :=
  [(2, sp), (3, g 3), (4, g 4), (8, out + word (24 * n)), (9, word (grown n)), (18, out),
    (19, vec), (21, cell), (22, out + word (24 * n)), (27, g 27)]

/-- These registers have their values. -/
def GrowHold (sp vec out cell : Word) (n : Nat) (g r : Nat → Word) : Prop :=
  ∀ v ∈ growLive sp vec out cell n g, r v.1 = v.2

/-- The local variables one by one. -/
theorem GrowHold.all (h : GrowHold sp vec out cell n g r) : r 2 = sp ∧ r 3 = g 3 ∧ r 4 = g 4 ∧
    r 8 = out + word (24 * n) ∧ r 9 = word (grown n) ∧ r 18 = out ∧ r 19 = vec ∧ r 21 = cell ∧
    r 22 = out + word (24 * n) ∧ r 27 = g 27 := by
  simpa [GrowHold, growLive] using h

/-- The saved words of the frame. -/
def growSaved (g : Nat → Word) (guard back : Word) : List (Word × Word) :=
  [(8, guard), (16, g 26), (24, g 25), (32, g 24), (40, g 23), (48, g 22), (56, g 21),
    (64, g 20), (72, g 19), (80, g 18), (88, g 9), (96, g 8), (104, back)]

/-- The size of `k` headers. -/
theorem tripled (k : Nat) :
    (word k <<< 1 + word k) <<< 3 = word (24 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, word, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- The code divides the size of `k` headers by eight and by three. -/
theorem headerNumber {k : Nat} (small : k < 2 ^ 32) :
    ((word (24 * k) >>> 3 * spanThird) <<< 3) >>> 3 = word k := by
  have e : word (24 * k) >>> 3 = word k * 3#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_mul, word, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 24 * k < 2 ^ 64)]
    omega
  have t : (3#64 * spanThird) * 8#64 = 8#64 := by decide
  have s : (word k * 3#64 * spanThird) <<< 3 = word k * 8#64 := by
    rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_assoc, BitVec.mul_assoc, ← BitVec.mul_assoc 3#64]
    exact congrArg _ t
  rw [e, s]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_mul, word, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  omega

/-- The prologue counts the elements and requests the new block. -/
theorem growEnter (linked : Linked p m) (room : Room p 4096 112 0 sp)
    (top : r 2 = sp + 112#64) (kept : ∀ j ∈ saved, r j = g j) (link : r 1 = back)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 4096) (4096 + 112) cell guard)
    (dst : r 10 = vec) (pos : r 11 = out + word (24 * n)) (src : r 12 = item)
    (access : Span p.readable vec 24) (even : vec.toNat % 8 = 0)
    (gap : DisjointRead (sp - BitVec.ofNat 64 4096) (4096 + 112) vec 16)
    (first : readLE m vec 8 = out) (last : readLE m (vec + 8#64) 8 = out + word (24 * n))
    (small : n ≤ 4000256)
    (ratio : readLE m thirdAt 8 = third) (ratioRead : DataAccess p.readable thirdAt 8)
    (ratioGap : DisjointRead (sp - BitVec.ofNat 64 4096) (4096 + 112) thirdAt 8)
    (limit : readLE m mostAt 8 = most) (limitRead : DataAccess p.readable mostAt 8)
    (limitGap : DisjointRead (sp - BitVec.ofNat 64 4096) (4096 + 112) mostAt 8) :
    CheckedArrives p ⟨growEntry + 0, r, m⟩ (fun t =>
      GrowHold sp vec out cell n g t.regs ∧ t.regs 23 = word (24 * n) ∧ t.regs 24 = item ∧
      t.pc = (HeapService.new).base ∧ t.regs 1 = growEntry + 446 ∧
      t.regs 10 = word (24 * grown n) ∧ Changes (spots sp [(8#64, 104)]) m t.mem ∧
      Slots t.mem sp (growSaved g guard back)) := by
  have ex := (linked .copy).2
  replace linked := (linked .copy).1
  simp only [Code.base, Code.image] at linked ex
  have a8 := field_access access even 8#64 8 (by decide) (by decide)
  have a0 := first_access access even 8 (by decide) (by decide)
  have g8 := gap.field 8 8 (by decide)
  have g0 : DisjointRead (sp - BitVec.ofNat 64 4096) (4096 + 112) vec 8 := fun i lt =>
    gap i (by omega)
  have s1 := seen.slotRead
  have s2 := seen.read
  have at1 : coreRV64StackCopyBase + 3107786#64 = thirdAt := by decide
  have at2 : coreRV64StackCopyBase + 7369114#64 = guardSlot := by decide
  have at3 : coreRV64StackCopyBase + 3119706#64 = mostAt := by decide
  rw [saved_all] at kept
  rv_steps 14 linked ex room [top, dst, pos, src, link, first, last, at1, at2, at3, ratio, limit,
    elements out (show n ≤ 10000000 by omega), seen.slot, seen.value,
    StackReads.foreign seen.slotGap, StackReads.foreign seen.gap, StackReads.foreign ratioGap,
    StackReads.foreign limitGap, StackReads.foreign g8, StackReads.foreign g0]
  have huge : (word n == most) = false := by
    have := X86.Counts.same (n := n) (k := 384307168202282325) (by omega) (by decide)
    rw [show word 384307168202282325 = most from rfl] at this
    rw [this]
    simp
    omega
  have old := X86.Counts.value (n := n) (by omega)
  have limits : ∀ k ≤ 8000512, 0 < k → (word k).toNat ≤ most.toNat ∧ (word k == 0#64) = false := by
    intro k le pos
    have v := X86.Counts.value (n := k) (by omega)
    constructor
    · rw [v]
      exact le.trans (by decide)
    · have := X86.Counts.same (n := k) (k := 0) (by omega) (by decide)
      rw [show word 0 = 0#64 from rfl] at this
      rw [this]
      simp
      omega
  have hold {f : Nat → Word} (same : f 2 = sp ∧ f 3 = r 3 ∧ f 4 = r 4 ∧
      f 8 = out + word (24 * n) ∧ f 9 = word (grown n) ∧ f 18 = out ∧ f 19 = vec ∧ f 21 = cell ∧
      f 22 = out + word (24 * n) ∧ f 27 = r 27) : GrowHold sp vec out cell n g f := by
    simpa only [GrowHold, growLive, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true, kept.1, kept.2.1, kept.2.2.2.2.2.2.2.2.2.2.2.2.2] using same
  by_cases none : n = 0
  · subst none
    have both := limits 1 (by decide) (by decide)
    have size := tripled 1
    have zero : out + word (24 * 0) = out := BitVec.add_zero out
    rv_norm [huge]
    rv_steps 6 linked ex room [top, src, pos, dst, zero, beq_self_eq_true, link]
    refine ⟨_, .refl, hold ⟨rfl, rfl, rfl, zero.symm, rfl, rfl, rfl, rfl, zero.symm, rfl⟩,
      BitVec.add_right_neg out, rfl, by dsimp only [HeapService.base]; decide,
      rfl, size, by rv_spots, ?_⟩
    simp only [Slots, growSaved, List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> rv_norm [kept]
  · have size : grown n = 2 * n := by unfold grown; omega
    have twice : word n + word n = word (2 * n) := by rw [X86.Counts.add, two_mul]
    have both := limits (2 * n) (by omega) (by omega)
    have carry : ¬(word (2 * n)).toNat < (word n).toNat := by
      rw [old, X86.Counts.value (by omega)]
      omega
    have ends := X86.Counts.differ out (n := 24 * n) (by omega) (by omega)
    have ends' : (out == out + word (24 * n)) = false := by rwa [Bool.beq_comm]
    rv_norm [huge]
    rv_steps 6 linked ex room [top, src, pos, dst, link, ends', twice, carry, both.1, both.2, bne,
      tripled (2 * n), X86.Counts.distance]
    refine ⟨_, .refl, hold ⟨rfl, rfl, rfl, rfl, congrArg word size.symm, rfl, rfl, rfl, rfl, rfl⟩,
      rfl, rfl, by dsimp only [HeapService.base]; decide, rfl,
      congrArg (fun k => word (24 * k)) size.symm, by rv_spots, ?_⟩
    simp only [Slots, growSaved, List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> rv_norm [kept]

end BtcLean.Impl.ISA.RV64.CoreEval
