import BtcLean.Impl.ISA.RV64.CoreEvalAppendCode
import BtcLean.Impl.ISA.RV64.CoreEvalAppendStore
import BtcLean.Impl.ISA.RV64.CoreEvalDupCode
import BtcLean.Impl.ISA.RV64.CoreEvalSlice

/-!
  # The copy of OP_FROMALTSTACK in place on RV64

  The new header is cleared, gets a block with room for the contents, and
  then the contents. The end of the main stack moves last. Registers hold
  both ends of the alternative stack during these steps.

  Checked claims:
  * The machine steps between the calls, for an empty element, for one byte
    and for more bytes.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

set_option maxRecDepth 65536

private def pullRaw := isa_region coreRV64EvalScript 3174 120
private def pullNullRaw := isa_region coreRV64EvalScript 11360 6
private def pullByteRaw := isa_region coreRV64EvalScript 13238 20

private def pullCode := pullRaw.val
private def pullNullCode := pullNullRaw.val
private def pullByteCode := pullByteRaw.val

private def pullSlice : Slice := ⟨3174, pullCode, by decide +kernel, _, by decide +kernel,
  pullRaw.property⟩
private def pullNullSlice : Slice := ⟨11360, pullNullCode, by decide +kernel, _,
  by decide +kernel, pullNullRaw.property⟩
private def pullByteSlice : Slice := ⟨13238, pullByteCode, by decide +kernel, _,
  by decide +kernel, pullByteRaw.property⟩

variable {p : Permissions} {m : Memory} {sp vec head place stop altHi altLo a b : Word}
  {r : Nat → Word} {n : Nat}

/-- With room the handler clears the new header. A nonempty element needs a
block. -/
theorem fromAltBlank (linked : Linked p m) (from_ : r 8 = head) (at_ : r 20 = place)
    (cap : r 14 = stop) (some : place ≠ stop) (write : Span p.writable place 24)
    (even : place.toNat % 8 = 0) (source : Span p.readable head 24)
    (headEven : head.toNat % 8 = 0) (begin_ : readLE m head 8 = a)
    (end_ : readLE m (head + 8#64) 8 = a + word n) (short : n ≤ 520) :
    CheckedArrives p ⟨evalEntry + 3174, r, m⟩ (fun t =>
      Changes [(place, 24)] m t.mem ∧ (∀ j ∈ evalKept, t.regs j = r j) ∧
      Regs [(8, head), (20, place), (25, word n)] t.regs ∧
      if n = 0 then t.pc = evalEntry + 3234 ∧ t.regs 13 = r 13 ∧ t.regs 26 = r 26 ∧ t.regs 15 = 0
      else t.pc = (HeapService.new).base ∧ t.regs 1 = evalEntry + 3228 ∧
        t.regs 10 = word n) := by
  have w0 := first_access write even 8 (by decide) (by decide)
  have w8 := field_access write even 8#64 8 (by decide) (by decide)
  have w16 := field_access write even 16#64 8 (by decide) (by decide)
  have s8 := field_access source headEven 8#64 8 (by decide) (by decide)
  have s0 := first_access source headEven 8 (by decide) (by decide)
  have differ : (place == stop) = false := by simpa using some
  have built : Changes [(place, 24)] m (storeLE 8 (storeLE 8 (storeLE 8 m place 0#64)
      (place + 8#64) 0#64) (place + 16#64) 0#64) := by rv_objects
  refine enterSlice pullSlice pullCode 0 linked rfl (by decide) fun code ex => ?_
  by_cases none : n = 0
  · subst none
    have zero : a + word 0 = a := BitVec.add_zero a
    rv_steps 6 code ex linked [from_, at_, cap, differ, bne, begin_, end_, zero,
      beq_self_eq_true]
    refine enterSlice pullNullSlice pullNullCode 0 (linked.changes built
      (List.forall_mem_singleton.mpr write)) rfl (by decide) fun code ex => ?_
    rv_steps 1 code ex linked []
    exact ⟨_, .refl, built, by simp [evalKept, put_apply],
      by simp [Regs, put_apply, from_, at_, word], by dsimp only; decide, rfl, rfl, rfl⟩
  · have plus := signedNonneg (n := n) (by omega)
    have differ' := X86.Counts.differ a (n := n) (by omega) (by omega)
    simp only [none, ↓reduceIte]
    rv_steps 7 code ex linked [from_, at_, cap, differ, bne, begin_, end_, differ', plus,
      X86.Counts.span, X86.Counts.distance]
    exact ⟨_, .refl, built, by simp [evalKept, put_apply],
      by simp [Regs, put_apply, from_, at_], by dsimp only [HeapService.base]; decide, rfl, rfl⟩

/-- After the request both ends of the alternative stack are read again. -/
theorem fromAltBlock (linked : Linked p m) (room : Room p 65776 1744 0 sp) (top : r 2 = sp)
    (alt : readLE m (sp + 336#64) 8 = altLo) (altEnd : readLE m (sp + 344#64) 8 = altHi) :
    CheckedArrives p ⟨evalEntry + 3228, r, m⟩ (fun t => t = ⟨evalEntry + 3234,
      Btcd.RiscV.put (Btcd.RiscV.put (Btcd.RiscV.put r 26 altLo) 13 altHi) 15 (r 10), m⟩) := by
  refine enterSlice pullSlice pullCode 54 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [top, alt, altEnd] 60
  exact ⟨_, .refl, by congr 1⟩

/-- The new block goes into the header. An empty element and a single byte
need no call. A call saves X13 in the frame. -/
theorem fromAltFill (linked : Linked p m) (room : Room p 65776 1744 0 sp) (top : r 2 = sp)
    (from_ : r 8 = head) (at_ : r 20 = place) (block : r 15 = b) (size : r 25 = word n)
    (altEnd : r 13 = altHi) (alt : r 26 = altLo)
    (write : Span p.writable place 24) (even : place.toNat % 8 = 0)
    (source : Span p.readable head 24) (headEven : head.toNat % 8 = 0)
    (apart : Apart (place, 24) (head, 24)) (begin_ : readLE m head 8 = a)
    (end_ : readLE m (head + 8#64) 8 = a + word n) (short : n ≤ 520)
    (read : n ≠ 0 → DataAccess p.readable a 1) (into : n ≠ 0 → DataAccess p.writable b 1) :
    CheckedArrives p ⟨evalEntry + 3234, r, m⟩ (fun t => ∃ heap,
      Changes [(place, 24)] m heap ∧ readLE heap place 8 = b ∧
      readLE heap (place + 16#64) 8 = b + word n ∧ (∀ j ∈ evalKept, t.regs j = r j) ∧
      Regs [(8, word n), (20, place), (26, altLo)] t.regs ∧
      if n ≤ 1 then t.pc = evalEntry + 3282 ∧ t.regs 15 = b ∧ t.regs 13 = altHi ∧
        t.mem = if n = 0 then heap else storeLE 1 heap b (readLE heap a 1)
      else t.mem = storeLE 8 heap (sp + 120#64) altHi ∧ t.pc = (HeapService.move).base ∧
        t.regs 1 = evalEntry + 3278 ∧ t.regs 10 = b ∧ t.regs 11 = a ∧ t.regs 12 = word n) := by
  have w0 := first_access write even 8 (by decide) (by decide)
  have w8 := field_access write even 8#64 8 (by decide) (by decide)
  have w16 := field_access write even 16#64 8 (by decide) (by decide)
  have s8 := field_access source headEven 8#64 8 (by decide) (by decide)
  have s0 := first_access source headEven 8 (by decide) (by decide)
  have cond := signedOver (n := n) (k := 1) (by omega) (by omega)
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
  refine enterSlice pullSlice pullCode 60 linked rfl (by decide) fun code ex => ?_
  rv_steps 3 code ex room [from_, at_, block, size]
  rw [← eq] at code ⊢
  have now := linked.changes built (List.forall_mem_singleton.mpr write)
  rv_steps 1 code ex room [from_, at_, block, size, begin', end', cond,
    X86.Counts.span, X86.Counts.distance]
  by_cases few : n ≤ 1
  · have small := decide_eq_false (show ¬1 < n by omega)
    simp only [small, few, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex room []
    refine enterSlice pullByteSlice pullByteCode 0 now rfl (by decide) fun code ex => ?_
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp few with rfl | rfl
    · have same : (word 0 == 1#64) = false := by decide
      rv_steps 2 code ex linked [same]
      exact ⟨_, .refl, heap, built, one, by simpa [word] using two, by simp [evalKept, put_apply],
        by simp [Regs, put_apply, at_, alt], by dsimp only; decide, block, altEnd, rfl⟩
    · have same : (word 1 == 1#64) = true := by decide
      have fromA := read (by decide)
      have intoB := into (by decide)
      rv_steps 3 code ex linked [same, block]
      exact ⟨_, .refl, heap, built, one, two, by simp [evalKept, put_apply],
        by simp [Regs, put_apply, at_, alt], by dsimp only; decide, block, altEnd, rfl⟩
  · have big := decide_eq_true (show 1 < n by omega)
    simp only [big, few, ↓reduceIte]
    rv_steps 2 code ex room [block, top, altEnd]
    exact ⟨_, .refl, heap, built, one, two, by simp [evalKept, put_apply],
        by simp [Regs, put_apply, at_, alt], rfl, by dsimp only [HeapService.base]; decide,
        rfl, rfl, rfl, rfl⟩

/-- memmove returns the start of the copy, and X13 is loaded again. -/
theorem fromAltCopied (linked : Linked p m) (room : Room p 65776 1744 0 sp) (top : r 2 = sp)
    (altEnd : readLE m (sp + 120#64) 8 = altHi) :
    CheckedArrives p ⟨evalEntry + 3278, r, m⟩ (fun t =>
      t = ⟨evalEntry + 3282, Btcd.RiscV.put (Btcd.RiscV.put r 13 altHi) 15 (r 10), m⟩) := by
  refine enterSlice pullSlice pullCode 104 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [top, altEnd] 108
  exact ⟨_, .refl, by congr 1⟩

/-- The end of the element and the end of the main stack are stored. -/
theorem fromAltPublish (linked : Linked p m) (vecAt : r 9 = vec) (at_ : r 20 = place)
    (block : r 15 = b) (size : r 8 = word n) (readVec : Span p.readable vec 24)
    (writeVec : Span p.writable vec 24) (evenVec : vec.toNat % 8 = 0)
    (last : readLE m (vec + 8#64) 8 = place) (write : Span p.writable place 24)
    (even : place.toNat % 8 = 0) (apart : Apart (vec, 24) (place, 24)) :
    CheckedArrives p ⟨evalEntry + 3282, r, m⟩ (fun t =>
      t.pc = evalEntry + 3294 ∧ (∀ j ∈ evalKept, t.regs j = r j) ∧ t.regs 13 = r 13 ∧
      t.regs 26 = r 26 ∧ Changes [(place, 24), (vec + 8#64, 8)] m t.mem ∧
      readLE t.mem place 8 = readLE m place 8 ∧ readLE t.mem (place + 8#64) 8 = b + word n ∧
      readLE t.mem (place + 16#64) 8 = readLE m (place + 16#64) 8 ∧
      readLE t.mem (vec + 8#64) 8 = place + 24#64) := by
  have w8 := field_access write even 8#64 8 (by decide) (by decide)
  have v8 := field_access readVec evenVec 8#64 8 (by decide) (by decide)
  have x8 := field_access writeVec evenVec 8#64 8 (by decide) (by decide)
  refine enterSlice pullSlice pullCode 108 linked rfl (by decide) fun code ex => ?_
  rv_steps 2 code ex linked [vecAt, at_, last, block, size] 120
  have slot : (vec + 8#64, 8) ∈ [(place, 24), (vec + 8#64, 8)] := by simp
  refine ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], rfl, rfl,
    (Changes.store List.mem_cons_self (off := 8) (by decide) rfl _ _).trans
      (.store slot (off := 0) (by decide) (by simp) _ _), ?_, ?_, ?_, X86.StackReads.eight _ _ _⟩
  · rw [apart.fieldsRight 8#64 (by decide) (by decide), X86.StackReads.topSkips _ (by decide)]
  · rw [apart.fields 8#64 8#64 (by decide) (by decide), X86.StackReads.eight]
  · rw [apart.fields 8#64 16#64 (by decide) (by decide), X86.StackReads.skip _ _ (by decide)]

end BtcLean.Impl.ISA.RV64.CoreEval
