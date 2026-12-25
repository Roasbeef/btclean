import BtcLean.Impl.ISA.RV64.CoreEvalAppendCode
import BtcLean.Impl.ISA.RV64.CoreEvalAppendStore
import BtcLean.Impl.ISA.RV64.CoreEvalDupCode
import BtcLean.Impl.ISA.RV64.CoreEvalSlice

/-!
  # The copy of OP_TOALTSTACK in place on RV64

  The new header is cleared, gets a block with room for the contents, and
  then the contents. The end of the alternative stack moves last.

  Checked claims:
  * The machine steps between the calls, for an empty element, for one byte
    and for more bytes.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open X86 (StackReads.foreign)

set_option maxRecDepth 65536

private def copyRaw := isa_region coreRV64EvalScript 4990 112
private def copyNullRaw := isa_region coreRV64EvalScript 11338 8
private def copyByteRaw := isa_region coreRV64EvalScript 13658 20

private def copyCode := copyRaw.val
private def copyNullCode := copyNullRaw.val
private def copyByteCode := copyByteRaw.val

private def copySlice : Slice := ⟨4990, copyCode, by decide +kernel, _, by decide +kernel,
  copyRaw.property⟩
private def copyNullSlice : Slice := ⟨11338, copyNullCode, by decide +kernel, _,
  by decide +kernel, copyNullRaw.property⟩
private def copyByteSlice : Slice := ⟨13658, copyByteCode, by decide +kernel, _,
  by decide +kernel, copyByteRaw.property⟩

variable {p : Permissions} {m : Memory} {sp head place stop a b : Word} {r : Nat → Word} {n : Nat}

/-- With room the handler clears the new header. A nonempty element needs a
block. -/
theorem toAltBlank (linked : Linked p m) (from_ : r 8 = head) (at_ : r 20 = place)
    (cap : r 14 = stop) (some : place ≠ stop) (write : Span p.writable place 24)
    (even : place.toNat % 8 = 0) (source : Span p.readable head 24)
    (headEven : head.toNat % 8 = 0) (begin_ : readLE m head 8 = a)
    (end_ : readLE m (head + 8#64) 8 = a + word n) (short : n ≤ 520) :
    CheckedArrives p ⟨evalEntry + 4990, r, m⟩ (fun t =>
      Changes [(place, 24)] m t.mem ∧ (∀ j ∈ evalKept, t.regs j = r j) ∧
      Regs [(8, head), (20, place), (25, word n)] t.regs ∧
      if n = 0 then t.pc = evalEntry + 5048 ∧ t.regs 26 = place ∧ t.regs 15 = 0
      else t.pc = (HeapService.new).base ∧ t.regs 1 = evalEntry + 5044 ∧
        t.regs 10 = word n) := by
  have w0 := first_access write even 8 (by decide) (by decide)
  have w8 := field_access write even 8#64 8 (by decide) (by decide)
  have w16 := field_access write even 16#64 8 (by decide) (by decide)
  have s8 := field_access source headEven 8#64 8 (by decide) (by decide)
  have s0 := first_access source headEven 8 (by decide) (by decide)
  have differ : (place == stop) = false := by simpa using some
  have built : Changes [(place, 24)] m (storeLE 8 (storeLE 8 (storeLE 8 m place 0#64)
      (place + 8#64) 0#64) (place + 16#64) 0#64) := by rv_objects
  refine enterSlice copySlice copyCode 0 linked rfl (by decide) fun code ex => ?_
  by_cases none : n = 0
  · subst none
    have zero : a + word 0 = a := BitVec.add_zero a
    rv_steps 6 code ex linked [from_, at_, cap, differ, bne, begin_, end_, zero,
      beq_self_eq_true]
    refine enterSlice copyNullSlice copyNullCode 0 (linked.changes built
      (List.forall_mem_singleton.mpr write)) rfl (by decide) fun code ex => ?_
    rv_steps 1 code ex linked [at_]
    exact ⟨_, .refl, built, by simp [evalKept, put_apply],
      by simp [Regs, put_apply, from_, at_, word], by dsimp only; decide, rfl, rfl⟩
  · have plus := signedNonneg (n := n) (by omega)
    have differ' := X86.Counts.differ a (n := n) (by omega) (by omega)
    simp only [none, ↓reduceIte]
    rv_steps 7 code ex linked [from_, at_, cap, differ, bne, begin_, end_, differ', plus,
      X86.Counts.span, X86.Counts.distance]
    exact ⟨_, .refl, built, by simp [evalKept, put_apply],
      by simp [Regs, put_apply, from_, at_], by dsimp only [HeapService.base]; decide, rfl, rfl⟩

/-- After the request the end of the alternative stack is read again. -/
theorem toAltBlock (linked : Linked p m) (room : Room p 65776 1744 0 sp) (top : r 2 = sp)
    (altEnd : readLE m (sp + 344#64) 8 = place) :
    CheckedArrives p ⟨evalEntry + 5044, r, m⟩ (fun t =>
      t = ⟨evalEntry + 5048, Btcd.RiscV.put (Btcd.RiscV.put r 26 place) 15 (r 10), m⟩) := by
  refine enterSlice copySlice copyCode 54 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [top, altEnd] 58
  exact ⟨_, .refl, by congr 1⟩

/-- The new block goes into the header. An empty element and a single byte
need no call. -/
theorem toAltFill (linked : Linked p m) (from_ : r 8 = head) (at_ : r 20 = place)
    (ended : r 26 = place) (block : r 15 = b) (size : r 25 = word n)
    (write : Span p.writable place 24) (even : place.toNat % 8 = 0)
    (source : Span p.readable head 24) (headEven : head.toNat % 8 = 0)
    (apart : Apart (place, 24) (head, 24)) (begin_ : readLE m head 8 = a)
    (end_ : readLE m (head + 8#64) 8 = a + word n) (short : n ≤ 520)
    (read : n ≠ 0 → DataAccess p.readable a 1) (into : n ≠ 0 → DataAccess p.writable b 1) :
    CheckedArrives p ⟨evalEntry + 5048, r, m⟩ (fun t => ∃ heap,
      Changes [(place, 24)] m heap ∧ readLE heap place 8 = b ∧
      readLE heap (place + 16#64) 8 = b + word n ∧ (∀ j ∈ evalKept, t.regs j = r j) ∧
      Regs [(8, word n), (20, place), (26, place)] t.regs ∧
      if n ≤ 1 then t.pc = evalEntry + 5092 ∧ t.regs 15 = b ∧
        t.mem = if n = 0 then heap else storeLE 1 heap b (readLE heap a 1)
      else t.mem = heap ∧ t.pc = (HeapService.move).base ∧ t.regs 1 = evalEntry + 5090 ∧
        t.regs 10 = b ∧ t.regs 11 = a ∧ t.regs 12 = word n) := by
  have w0 := first_access write even 8 (by decide) (by decide)
  have w8 := field_access write even 8#64 8 (by decide) (by decide)
  have w16 := field_access write even 16#64 8 (by decide) (by decide)
  have s8 := field_access source headEven 8#64 8 (by decide) (by decide)
  have s0 := first_access source headEven 8 (by decide) (by decide)
  have cond := signedOver (n := n) (k := 1) (by omega) (by omega)
  have far : DisjointRead place 24 head 24 := apart.reads
  have f8 := far.field 8 8 (by decide)
  have f0 : DisjointRead place 24 head 8 := by simpa using far.field 0 8 (by decide)
  obtain ⟨heap, eq⟩ : ∃ heap, heap = storeLE 8 (storeLE 8 (storeLE 8 m place b) (place + 8#64) b)
      (place + 16#64) (word n + b) := ⟨_, rfl⟩
  have built : Changes [(place, 24)] m heap := by rw [eq]; rv_objects
  have one : readLE heap place 8 = b := by rv_norm [eq]
  have two : readLE heap (place + 16#64) 8 = b + word n := by
    rv_norm [eq]
    exact BitVec.add_comm _ _
  have clear : Clear [(place, 24)] head 24 := Clear.apart (r := (head, 24))
    (List.forall_mem_singleton.mpr apart)
  have begin' : readLE heap head 8 = a :=
    (built.read (by simpa using clear.field 0 8 (by decide))).trans begin_
  have end' : readLE heap (head + 8#64) 8 = a + word n :=
    (built.read (clear.field 8 8 (by decide))).trans end_
  refine enterSlice copySlice copyCode 58 linked rfl (by decide) fun code ex => ?_
  rv_steps 3 code ex linked [from_, at_, ended, block, size]
  rw [← eq] at code ⊢
  have now := linked.changes built (List.forall_mem_singleton.mpr write)
  rv_steps 1 code ex linked [from_, at_, ended, block, size, begin', end', cond,
    X86.Counts.span, X86.Counts.distance]
  by_cases few : n ≤ 1
  · have small := decide_eq_false (show ¬1 < n by omega)
    simp only [small, few, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex linked []
    refine enterSlice copyByteSlice copyByteCode 0 now rfl (by decide) fun code ex => ?_
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp few with rfl | rfl
    · have same : (word 0 == 1#64) = false := by decide
      rv_steps 2 code ex linked [same]
      exact ⟨_, .refl, heap, built, one, by simpa [word] using two, by simp [evalKept, put_apply],
        by simp [Regs, put_apply, at_, ended], by dsimp only; decide, block, rfl⟩
    · have same : (word 1 == 1#64) = true := by decide
      have fromA := read (by decide)
      have intoB := into (by decide)
      rv_steps 3 code ex linked [same, block]
      exact ⟨_, .refl, heap, built, one, two, by simp [evalKept, put_apply],
        by simp [Regs, put_apply, at_, ended], by dsimp only; decide, block, rfl⟩
  · have big := decide_eq_true (show 1 < n by omega)
    simp only [big, few, ↓reduceIte]
    rv_steps 1 code ex linked [block]
    exact ⟨_, .refl, heap, built, one, two, by simp [evalKept, put_apply],
        by simp [Regs, put_apply, at_, ended], rfl, by dsimp only [HeapService.base]; decide,
        rfl, rfl, rfl, rfl⟩

/-- memmove returns the start of the copy. -/
theorem toAltCopied (linked : Linked p m) :
    CheckedArrives p ⟨evalEntry + 5090, r, m⟩ (fun t =>
      t = ⟨evalEntry + 5092, Btcd.RiscV.put r 15 (r 10), m⟩) := by
  refine enterSlice copySlice copyCode 100 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex linked [] 102
  exact ⟨_, .refl, by congr 1⟩

/-- The end of the element and the end of the alternative stack are
stored. -/
theorem toAltPublish (linked : Linked p m) (room : Room p 65776 1744 0 sp) (top : r 2 = sp)
    (at_ : r 20 = place) (ended : r 26 = place) (block : r 15 = b) (size : r 8 = word n)
    (write : Span p.writable place 24) (even : place.toNat % 8 = 0)
    (away : Apart (place, 24) (sp - BitVec.ofNat 64 65776, 67520)) :
    CheckedArrives p ⟨evalEntry + 5092, r, m⟩ (fun t =>
      t.pc = evalEntry + 5102 ∧ (∀ j ∈ evalKept, t.regs j = r j) ∧
      Changes [(place, 24), (sp + 344#64, 8)] m t.mem ∧
      readLE t.mem place 8 = readLE m place 8 ∧ readLE t.mem (place + 8#64) 8 = b + word n ∧
      readLE t.mem (place + 16#64) 8 = readLE m (place + 16#64) 8 ∧
      readLE t.mem (sp + 344#64) 8 = place + 24#64) := by
  have w8 := field_access write even 8#64 8 (by decide) (by decide)
  refine enterSlice copySlice copyCode 102 linked rfl (by decide) fun code ex => ?_
  rv_steps 2 code ex room [top, at_, ended, block, size] 112
  have low : DisjointRead (sp - BitVec.ofNat 64 65776) 67520 place 24 := away.symm.reads
  have p0 : DisjointRead (sp - BitVec.ofNat 64 65776) 67520 place 8 := by
    simpa using low.field 0 8 (by decide)
  have p8 := low.field 8 8 (by decide)
  have p16 := low.field 16 8 (by decide)
  have slot : (sp + 344#64, 8) ∈ [(place, 24), (sp + 344#64, 8)] := by simp
  refine ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply],
    (Changes.store List.mem_cons_self (off := 8) (by decide) rfl _ _).trans
      (.store slot (off := 0) (by decide) (by simp) _ _), ?_, ?_, ?_, ?_⟩
  · rv_norm [StackReads.foreign p0]
  · rv_norm [StackReads.foreign p8]
  · rv_norm [StackReads.foreign p16]
  · rv_norm [at_]

end BtcLean.Impl.ISA.RV64.CoreEval
