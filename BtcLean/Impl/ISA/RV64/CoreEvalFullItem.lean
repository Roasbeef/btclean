import BtcLean.Impl.ISA.RV64.CoreEvalGrowItem
import BtcLean.Impl.ISA.RV64.CoreEvalHelperPush

/-!
  # The new block in the push function on RV64

  When the block of the headers is full, the push function takes a block of
  twice the size. The new header goes behind the place of the old ones.

  Checked claims:
  * `fullAsk`: the request has room for twice the old number of headers, and
    for one header if there was no block.
  * `fullItem` and `fullPlace`: the contents get a block of their size, and
    the header names it before the copy.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply)
open BtcLean.Impl.ISA.Core (grown)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r g : Nat → Word}
  {sp vec out item cell place ptr array a : Word} {n len : Nat}

/-- The registers during the request for the block of the headers. -/
def fullOuter (g : Nat → Word) (out vec cell item : Word) (n : Nat) : Nat → Word
  | 8 => out + word (24 * n)
  | 9 => vec
  | 18 => cell
  | 19 => word (grown n)
  | 20 => out
  | 21 => 0
  | 22 => item
  | 23 => word (24 * n)
  | j => g j

/-- The registers during the request for the contents. -/
def fullInner (g : Nat → Word) (out vec cell item : Word) (n len : Nat) (array : Word) :
    Nat → Word :=
  put (put (put (fullOuter g out vec cell item n) 21 array) 23 (array + word (24 * n)))
    25 (word len)

/-- The registers during and after the copy. -/
def fullFilled (g : Nat → Word) (out vec cell item : Word) (n len : Nat) (array a : Word) :
    Nat → Word :=
  put (put (put (fullInner g out vec cell item n len array) 22 a) 24 (word len)) 25 (a + word len)

/-- The code counts the old headers and requests a block. -/
theorem fullAsk (helpers : StackHelpers p m)
    (hold : Regs (pushLive g sp (out + word (24 * n)) vec cell item) r)
    (rest : r 24 = g 24 ∧ r 25 = g 25) (dst : r 10 = vec)
    (access : Span p.readable vec 24) (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (small : n ≤ 4000256)
    (ratio : readLE m thirdAt 8 = third) (ratioRead : DataAccess p.readable thirdAt 8)
    (limit : readLE m mostAt 8 = most) (limitRead : DataAccess p.readable mostAt 8) :
    CheckedArrives p ⟨coreRV64StackPushBase + 188, r, m⟩ (fun t =>
      Calling (sp + 18446744073709551504#64) (fullOuter g out vec cell item n) m
        (HeapService.new).base (coreRV64StackPushBase + 460) t ∧
      t.regs 10 = word (24 * grown n)) := by
  have linked := (helpers .push).1
  have ex := (helpers .push).2
  simp only [Helper.base, Helper.image] at linked ex
  obtain ⟨r2, r3, r4, r8, r9, r18, r22, r26, r27⟩ := pushLive_all hold
  have a0 := first_access access even 8 (by decide) (by decide)
  have at1 : coreRV64StackPushBase + 3222704#64 = thirdAt := by decide
  have at2 : coreRV64StackPushBase + 3234624#64 = mostAt := by decide
  rv_steps 1 linked ex a0 [r8, dst, first, at1, at2, ratio, limit,
    elements out (show n ≤ 10000000 by omega)]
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
    have both := limits 1 (by decide) (by decide)
    have size := tripled 1
    have zero : out + word (24 * 0) = out := BitVec.add_zero out
    rv_norm [huge]
    rv_steps 6 linked ex a0 [r8, dst, first, zero, beq_self_eq_true]
    refine ⟨_, .refl, ⟨by dsimp only [HeapService.base]; decide, rfl, rfl, r2, ?_⟩, size⟩
    simp [saved, put_apply, fullOuter, grown, word, *]
  · have size : grown n = 2 * n := by unfold grown; omega
    have twice : word n + word n = word (2 * n) := by rw [X86.Counts.add, two_mul]
    have both := limits (2 * n) (by omega) (by omega)
    have carry : ¬(word (2 * n)).toNat < (word n).toNat := by
      rw [old, X86.Counts.value (by omega)]
      omega
    have ends := X86.Counts.differ out (n := 24 * n) (by omega) (by omega)
    have ends' : (out == out + word (24 * n)) = false := by rwa [Bool.beq_comm]
    rv_norm [huge]
    rv_steps 6 linked ex a0 [r8, dst, first, ends, ends', twice, carry, both.1, both.2, bne,
      tripled (2 * n), X86.Counts.distance]
    refine ⟨_, .refl, ⟨by dsimp only [HeapService.base]; decide, rfl, rfl, r2, ?_⟩,
      congrArg (fun k => word (24 * k)) size.symm⟩
    simp [saved, put_apply, fullOuter, *]

/-- The new header is cleared, and the function requests a block for the
contents. -/
theorem fullItem (helpers : StackHelpers p m) (top : r 2 = sp)
    (kept : ∀ j ∈ saved, r j = fullOuter g out vec cell item n j) (block : r 10 = array)
    (write : Span p.writable (array + word (24 * n)) 24)
    (even : (array + word (24 * n)).toNat % 8 = 0)
    (access : Span p.readable item 24) (evenItem : item.toNat % 8 = 0)
    (first : readLE m item 8 = ptr) (last : readLE m (item + 8#64) 8 = ptr + word len)
    (small : len ≤ 520) :
    CheckedArrives p ⟨coreRV64StackPushBase + 460, r, m⟩ (fun t =>
      Changes [(array + word (24 * n), 24)] m t.mem ∧
      if len = 0 then CallSite sp (fullFilled g out vec cell item n len array 0)
          (coreRV64StackPushBase + 332) t ∧ readLE t.mem (array + word (24 * n)) 8 = 0 ∧
        readLE t.mem (array + word (24 * n) + 16#64) 8 = 0
      else Calling sp (fullInner g out vec cell item n len array) t.mem (HeapService.new).base
        (coreRV64StackPushBase + 288) t ∧ t.regs 10 = word len) := by
  have linked := (helpers .push).1
  have ex := (helpers .push).2
  simp only [Helper.base, Helper.image] at linked ex
  rw [saved_all] at kept
  simp only [fullOuter] at kept
  obtain ⟨r3, r4, r8, r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27⟩ := kept
  have at_ : word (24 * n) + array = array + word (24 * n) := BitVec.add_comm _ _
  generalize place_ : array + word (24 * n) = place at *
  have i8 := field_access access evenItem 8#64 8 (by decide) (by decide)
  have i0 := first_access access evenItem 8 (by decide) (by decide)
  have w8 := field_access write even 8#64 8 (by decide) (by decide)
  have w16 := field_access write even 16#64 8 (by decide) (by decide)
  have w0 := first_access write even 8 (by decide) (by decide)
  rv_steps 3 linked ex w0 [r22, r23, block, first, last, at_]
  by_cases none : len = 0
  · subst none
    have zero : ptr + word 0 = ptr := BitVec.add_zero ptr
    rv_steps 4 linked ex w0 [r22, r23, block, first, last, at_, zero, BitVec.sub_self, bne,
      beq_self_eq_true] 332
    refine ⟨_, .refl, by rv_fields, ⟨rfl, by simp [put_apply, top], ?_⟩, by rv_norm [at_],
      by rv_norm [at_]⟩
    simp [saved, put_apply, fullOuter, fullInner, fullFilled, word, *]
  · have plus := signedMinus (n := len) (by omega)
    have differ := X86.Counts.differ ptr (n := len) (by omega) (by omega)
    rv_steps 3 linked ex w0 [r22, r23, block, first, last, at_, differ, bne, plus,
      X86.Counts.distance]
    simp only [none, ↓reduceIte]
    refine ⟨_, .refl, by rv_fields, ⟨by dsimp only [HeapService.base]; decide, rfl, rfl,
      by simp [put_apply, top], ?_⟩, rfl⟩
    simp [saved, put_apply, fullOuter, fullInner, *]

/-- The header receives the block, and the copy starts. A single byte is
copied without a call. -/
theorem fullPlace (helpers : StackHelpers p m) (top : r 2 = sp)
    (kept : ∀ j ∈ saved, r j = fullInner g out vec cell item n len array j) (block : r 10 = a)
    (write : Span p.writable (array + word (24 * n)) 24)
    (even : (array + word (24 * n)).toNat % 8 = 0)
    (access : Span p.readable item 24) (evenItem : item.toNat % 8 = 0)
    (first : readLE m item 8 = ptr) (last : readLE m (item + 8#64) 8 = ptr + word len)
    (pos : 0 < len) (small : len ≤ 520) (from_ : DataAccess p.readable ptr 1)
    (into : DataAccess p.writable a 1) :
    CheckedArrives p ⟨coreRV64StackPushBase + 288, r, m⟩ (fun t => ∃ heap,
      Changes [(array + word (24 * n), 24)] m heap ∧
      readLE heap (array + word (24 * n)) 8 = a ∧
      readLE heap (array + word (24 * n) + 16#64) 8 = a + word len ∧
      if len = 1 then CallSite sp (fullFilled g out vec cell item n len array a)
          (coreRV64StackPushBase + 332) t ∧ t.mem = storeLE 1 heap a (readLE heap ptr 1)
      else Calling sp (fullFilled g out vec cell item n len array a) heap (HeapService.move).base
        (coreRV64StackPushBase + 332) t ∧ t.regs 10 = a ∧ t.regs 11 = ptr ∧
        t.regs 12 = word len) := by
  have linked := (helpers .push).1
  have ex := (helpers .push).2
  simp only [Helper.base, Helper.image] at linked ex
  rw [saved_all] at kept
  simp only [fullInner, fullOuter, put_apply, Nat.reduceEqDiff, ↓reduceIte] at kept
  obtain ⟨r3, r4, r8, r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27⟩ := kept
  generalize place_ : array + word (24 * n) = place at *
  have i8 := field_access access evenItem 8#64 8 (by decide) (by decide)
  have i0 := first_access access evenItem 8 (by decide) (by decide)
  have w8 := field_access write even 8#64 8 (by decide) (by decide)
  have w16 := field_access write even 16#64 8 (by decide) (by decide)
  have w0 := first_access write even 8 (by decide) (by decide)
  rv_steps 4 linked ex w0 [r22, r23, r25, block, first, last, X86.Counts.span,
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
    rv_steps 3 linked ex w0 [r22, r23, show word 1 = 1#64 from rfl, beq_self_eq_true, bne, block]
      332
    refine ⟨_, .refl, _, built, one, two, ⟨rfl, by simp [put_apply, top], ?_⟩, rfl⟩
    simp [saved, put_apply, fullOuter, fullInner, fullFilled, *]
  · rv_norm [show ¬len ≤ 1 by omega]
    rv_steps 1 linked ex w0 [r22, r23, block]
    simp only [single, ↓reduceIte]
    refine ⟨_, .refl, _, built, one, two, ⟨by dsimp only [HeapService.base]; decide, rfl, rfl,
      by simp [put_apply, top], ?_⟩, block, rfl, rfl⟩
    simp [saved, put_apply, fullOuter, fullInner, fullFilled, *]

end BtcLean.Impl.ISA.RV64.CoreEval
