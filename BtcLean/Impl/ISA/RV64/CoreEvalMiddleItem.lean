import BtcLean.Impl.ISA.RV64.CoreEvalGrowItem
import BtcLean.Impl.ISA.RV64.CoreEvalMoveSteps

/-!
  # An insertion at any place of a full stack on RV64

  OP_TUCK inserts below the two top elements. If the outer block is full, it
  calls the function that moves the stack to a larger block. The function
  leaves the place of the new header free.

  Checked claims:
  * `middleEnter`: the first request has room for twice the old number of
    elements, and for one element if there was no block.
  * `middleItem` and `middlePlace`: the contents get a block of their size,
    and the header names it before the copy.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply DisjointRead)
open BtcLean.Impl.ISA.Core (grown)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)
open X86 (Slots StackReads.foreign)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r g : Nat → Word}
  {sp vec out item cell ptr back guard array a : Word} {i n len : Nat}

/-- The registers during the request for the block of the headers. -/
def middleOuter (g : Nat → Word) (out vec cell item : Word) (i n : Nat) : Nat → Word
  | 8 => out + word (24 * n)
  | 9 => word (grown n)
  | 18 => out
  | 19 => vec
  | 20 => 0
  | 21 => cell
  | 22 => out + word (24 * i)
  | 23 => word (24 * i)
  | 24 => item
  | j => g j

/-- The registers during the request for the contents. -/
def middleInner (g : Nat → Word) (out vec cell item : Word) (i n len : Nat) (array : Word) :
    Nat → Word :=
  put (put (put (middleOuter g out vec cell item i n) 20 array) 23 (array + word (24 * i)))
    26 (word len)

/-- The registers during and after the copy. -/
def middleFilled (g : Nat → Word) (out vec cell item : Word) (i n len : Nat) (array a : Word) :
    Nat → Word :=
  put (put (put (middleInner g out vec cell item i n len array) 24 a) 25 (word len)) 26
    (a + word len)

/-- The prologue counts the elements and requests the new block. -/
theorem middleEnter (linked : Linked p m) (room : Room p 4096 112 0 sp)
    (top : r 2 = sp + 112#64) (link : r 1 = back)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 4096) (4096 + 112) cell guard)
    (dst : r 10 = vec) (pos : r 11 = out + word (24 * i)) (src : r 12 = item)
    (access : Span p.readable vec 24) (even : vec.toNat % 8 = 0)
    (gap : DisjointRead (sp - BitVec.ofNat 64 4096) (4096 + 112) vec 16)
    (first : readLE m vec 8 = out) (last : readLE m (vec + 8#64) 8 = out + word (24 * n))
    (small : n ≤ 4000256) (le : i ≤ n)
    (ratio : readLE m thirdAt 8 = third) (ratioRead : DataAccess p.readable thirdAt 8)
    (ratioGap : DisjointRead (sp - BitVec.ofNat 64 4096) (4096 + 112) thirdAt 8)
    (limit : readLE m mostAt 8 = most) (limitRead : DataAccess p.readable mostAt 8)
    (limitGap : DisjointRead (sp - BitVec.ofNat 64 4096) (4096 + 112) mostAt 8) :
    CheckedArrives p ⟨growEntry + 0, r, m⟩ (fun t =>
      Calling sp (middleOuter r out vec cell item i n) t.mem (HeapService.new).base
        (growEntry + 446) t ∧ t.regs 10 = word (24 * grown n) ∧
      Changes (spots sp [(8#64, 104)]) m t.mem ∧ Slots t.mem sp (growSaved r guard back)) := by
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
  by_cases none : n = 0
  · subst none
    obtain rfl : i = 0 := by omega
    have both := limits 1 (by decide) (by decide)
    have size := tripled 1
    have zero : out + word (24 * 0) = out := BitVec.add_zero out
    rv_norm [huge]
    rv_steps 6 linked ex room [top, src, pos, dst, zero, beq_self_eq_true, link]
    refine ⟨_, .refl, ⟨by dsimp only [HeapService.base]; decide, rfl, rfl, by simp [put_apply],
      ?_⟩, size, by rv_spots, ?_⟩
    · simp [saved, put_apply, middleOuter, grown, word]
    simp only [Slots, growSaved, List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;>
      rv_norm [BitVec.add_zero]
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
    refine ⟨_, .refl, ⟨by dsimp only [HeapService.base]; decide, rfl, rfl, by simp [put_apply],
      ?_⟩, congrArg (fun k => word (24 * k)) size.symm, by rv_spots, ?_⟩
    · simp [saved, put_apply, middleOuter, size]
    simp only [Slots, growSaved, List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;>
      rv_norm [BitVec.add_zero]

/-- The new header is cleared, and the function requests a block for the
contents. -/
theorem middleItem (linked : Linked p m) (top : r 2 = sp)
    (kept : ∀ j ∈ saved, r j = middleOuter g out vec cell item i n j) (block : r 10 = array)
    (write : Span p.writable (array + word (24 * i)) 24)
    (even : (array + word (24 * i)).toNat % 8 = 0)
    (access : Span p.readable item 24) (evenItem : item.toNat % 8 = 0)
    (first : readLE m item 8 = ptr) (last : readLE m (item + 8#64) 8 = ptr + word len)
    (small : len ≤ 520) :
    CheckedArrives p ⟨growEntry + 446, r, m⟩ (fun t =>
      Changes [(array + word (24 * i), 24)] m t.mem ∧
      if len = 0 then CallSite sp (middleFilled g out vec cell item i n 0 array 0)
          (growEntry + 196) t ∧ readLE t.mem (array + word (24 * i)) 8 = 0 ∧
        readLE t.mem (array + word (24 * i) + 16#64) 8 = 0
      else Calling sp (middleInner g out vec cell item i n len array) t.mem (HeapService.new).base
        (growEntry + 152) t ∧ t.regs 10 = word len) := by
  have ex := (linked .copy).2
  replace linked := (linked .copy).1
  simp only [Code.base, Code.image] at linked ex
  rw [saved_all] at kept
  simp only [middleOuter] at kept
  obtain ⟨r3, r4, r8, r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27⟩ := kept
  have at_ : word (24 * i) + array = array + word (24 * i) := BitVec.add_comm _ _
  generalize place_ : array + word (24 * i) = place at *
  obtain ⟨i0, i8, i16⟩ := rowFields access evenItem
  obtain ⟨w0, w8, w16⟩ := rowFields write even
  rv_steps 5 linked ex w0 [r23, r24, block, first, last, at_] 108
  by_cases none : len = 0
  · subst none
    have zero : ptr + word 0 = ptr := BitVec.add_zero ptr
    rv_norm [zero, beq_self_eq_true]
    rv_steps 3 linked ex w0 [r23, r24, block, first, last, at_] 196
    refine ⟨_, .refl, by rv_fields, ⟨rfl, by simp [put_apply, top], ?_⟩, by rv_norm [at_],
      by rv_norm [at_]⟩
    simp [saved, put_apply, middleOuter, middleInner, middleFilled, word, *]
  · have plus := signedMinus (n := len) (by omega)
    have differ := X86.Counts.differ ptr (n := len) (by omega) (by omega)
    rv_norm [differ]
    rv_steps 2 linked ex w0 [r23, r24, block, first, last, at_, X86.Counts.span,
      X86.Counts.distance, plus, none]
    refine ⟨_, .refl, by rv_fields, ⟨by dsimp only [HeapService.base]; decide, rfl, rfl,
      by simp [put_apply, top], ?_⟩, rfl⟩
    simp [saved, put_apply, middleOuter, middleInner, *]

/-- The header receives the block, and the copy starts. A single byte is
copied without a call. -/
theorem middlePlace (linked : Linked p m) (top : r 2 = sp)
    (kept : ∀ j ∈ saved, r j = middleInner g out vec cell item i n len array j) (block : r 10 = a)
    (write : Span p.writable (array + word (24 * i)) 24)
    (even : (array + word (24 * i)).toNat % 8 = 0)
    (access : Span p.readable item 24) (evenItem : item.toNat % 8 = 0)
    (first : readLE m item 8 = ptr) (last : readLE m (item + 8#64) 8 = ptr + word len)
    (pos : 0 < len) (small : len ≤ 520) (from_ : DataAccess p.readable ptr 1)
    (into : DataAccess p.writable a 1) :
    CheckedArrives p ⟨growEntry + 152, r, m⟩ (fun t => ∃ heap,
      Changes [(array + word (24 * i), 24)] m heap ∧
      readLE heap (array + word (24 * i)) 8 = a ∧
      readLE heap (array + word (24 * i) + 16#64) 8 = a + word len ∧
      if len = 1 then CallSite sp (middleFilled g out vec cell item i n len array a)
          (growEntry + 196) t ∧ t.mem = storeLE 1 heap a (readLE heap ptr 1)
      else Calling sp (middleFilled g out vec cell item i n len array a) heap
        (HeapService.move).base (growEntry + 196) t ∧ t.regs 10 = a ∧ t.regs 11 = ptr ∧
        t.regs 12 = word len) := by
  have ex := (linked .copy).2
  replace linked := (linked .copy).1
  simp only [Code.base, Code.image] at linked ex
  rw [saved_all] at kept
  simp only [middleInner, middleOuter, put_apply, Nat.reduceEqDiff, ↓reduceIte] at kept
  obtain ⟨r3, r4, r8, r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27⟩ := kept
  generalize place_ : array + word (24 * i) = place at *
  obtain ⟨i0, i8, i16⟩ := rowFields access evenItem
  obtain ⟨w0, w8, w16⟩ := rowFields write even
  rv_steps 4 linked ex w0 [r23, r24, r26, block, first, last, X86.Counts.span,
    X86.Counts.distance, BitVec.add_comm (word len) a,
    signedUpTo (n := len) (k := 1) (by omega) (by decide)]
  have built : Changes [(place, 24)] m (storeLE 8 (storeLE 8 (storeLE 8 m place a)
      (place + 8#64) a) (place + 16#64) (a + word len)) := by rv_fields
  have one : readLE (storeLE 8 (storeLE 8 (storeLE 8 m place a) (place + 8#64) a) (place + 16#64)
      (a + word len)) place 8 = a := by rv_norm [r20]
  have two : readLE (storeLE 8 (storeLE 8 (storeLE 8 m place a) (place + 8#64) a) (place + 16#64)
      (a + word len)) (place + 16#64) 8 = a + word len := by rv_norm [r20]
  by_cases single : len = 1
  · subst single
    rv_norm [le_refl]
    rv_steps 3 linked ex w0 [r23, r24, show word 1 = 1#64 from rfl, beq_self_eq_true, bne, block]
      196
    refine ⟨_, .refl, _, built, one, two, ⟨rfl, by simp [put_apply, top], ?_⟩, rfl⟩
    simp [saved, put_apply, middleOuter, middleInner, middleFilled, *]
  · rv_norm [show ¬len ≤ 1 by omega]
    rv_steps 1 linked ex w0 [r23, r24, block]
    simp only [single, ↓reduceIte]
    refine ⟨_, .refl, _, built, one, two, ⟨by dsimp only [HeapService.base]; decide, rfl, rfl,
      by simp [put_apply, top], ?_⟩, block, rfl, rfl⟩
    simp [saved, put_apply, middleOuter, middleInner, middleFilled, *]

end BtcLean.Impl.ISA.RV64.CoreEval
