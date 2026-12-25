import BtcLean.Impl.ISA.X86.InterpreterAppendEnter
import BtcLean.Impl.ISA.X86.InterpreterCopySplit

/-!
  # A push of a copied vector by the push function on x86-64

  The outer block still has room. The function requests a block for the
  contents, copies them and stores the new end of the stack.

  Checked claims:
  * An empty vector needs no block, and one byte is copied directly.
  * The new header has all three pointers at the end.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp vec place a b c x : Word}
  {r g : Nat → Word} {f : Flags} {n : Nat}

/-- The callee-saved registers in this code. R12 is first the source and later
the length, and R13 is first the length and later the end of the block. -/
def copyRegs (g : Nat → Word) (place vec x y : Word) : Nat → Word :=
  put (put (put (put g 3 place) 5 vec) 12 x) 13 y

/-- The new header starts with null pointers, and the code requests a block. -/
theorem pushAskCopy (helpers : StackHelpers p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp + 18446744073709551520#64) (at_ : r 3 = place) (vecAt : r 5 = vec)
    (from_ : r 12 = b) (from' : r 6 = b) (rest : ∀ j ∈ [14, 15], r j = g j)
    (write : UserSpan p.writable place 24) (source : UserSpan p.readable b 24)
    (begin_ : readLE m b 8 = a) (end_ : readLE m (b + 8#64) 8 = a + word n) (short : n ≤ 520) :
    CheckedArrives p ⟨coreAMD64StackPushBase + 54, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes [(place, 24)] m heap ∧
      if n = 0 then t.pc = coreAMD64StackPushBase + 95 ∧ t.regs 4 = r 4 ∧ t.fsBase = fs ∧
        (∀ j ∈ calleeSaved, t.regs j = copyRegs g place vec b (word n) j) ∧ t.regs 1 = 0 ∧
        t.mem = heap
      else Calling (sp + 18446744073709551520#64) fs (copyRegs g place vec b (word n)) heap
        (HeapService.new).base (coreAMD64StackPushBase + 92) t ∧ t.regs 7 = word n) := by
  have linked := (helpers .push).1
  have ex := (helpers .push).2
  simp only [Helper.base, Helper.image] at linked ex
  have w16 : UserSpan p.writable (place + 16#64) 8 := write.field 16 8 (by decide)
  have w0 : UserSpan p.writable place 16 := by simpa using write.field 0 16 (by decide)
  have s8 : UserSpan p.readable (b + 8#64) 8 := source.field 8 8 (by decide)
  have s0 : UserSpan p.readable b 8 := by simpa using source.field 0 8 (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at rest
  obtain ⟨r14, r15⟩ := rest
  x86_steps 3 linked ex room [top, at_, vecAt, from_, from', begin_, end_, Counts.span,
    Counts.distance, sizeZero short]
  have gone : a + word n - a = word n := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  by_cases none : n = 0
  · simp only [none, decide_true, ↓reduceIte]
    x86_steps 1 linked ex room [none] 95
    refine ⟨by dsimp only; decide, _, .refl, _, ?_, rfl, by simp [put_apply, top], rfl, ?_,
      by simp [put_apply], rfl⟩
    · field_changes
    · simp [calleeSaved, put_apply, copyRegs, at_, vecAt, from_, r14, r15]
  · simp only [none, decide_false, Bool.false_eq_true, ↓reduceIte]
    x86_steps 2 linked ex room [top, gone, sizePlus short, Bool.false_eq_true, ↓reduceIte]
    have built : Changes [(place, 24)] m (storeLE 8 (storeLE 8 (storeLE 8 m (place + 16#64) 0#64)
        place 0#64) (place + 8#64) 0#64) := by field_changes
    refine ⟨by dsimp only; decide, _, .refl, _, built, ⟨by dsimp only [HeapService.base]; decide,
      rfl, ?_, ?_, ?_⟩, rfl⟩
    · rw [linkSlot_eq, BitVec.add_assoc]
      rfl
    · rw [linkSlot_eq, BitVec.add_assoc]
      rfl
    · simp [calleeSaved, put_apply, copyRegs, at_, vecAt, from_, r14, r15]

/-- After the request the block is in RCX. -/
theorem pushGotCopy (helpers : StackHelpers p m) :
    CheckedArrives p ⟨coreAMD64StackPushBase + 92, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64StackPushBase + 95 ∧ t.fsBase = fs ∧ t.regs = put r 1 (r 0) ∧ t.mem = m) := by
  have linked := (helpers .push).1
  have ex := (helpers .push).2
  simp only [Helper.base, Helper.image] at linked ex
  x86_steps 1 linked ex ex [] 95
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

/-- The header gets the block, and the copy starts. -/
theorem pushHoldCopy (helpers : StackHelpers p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp + 18446744073709551520#64)
    (kept : ∀ j ∈ calleeSaved, r j = copyRegs g place vec b (word n) j) (block : r 1 = c)
    (write : UserSpan p.writable place 24) (source : UserSpan p.readable b 24)
    (apart : DisjointRead place 24 b 24)
    (begin_ : readLE m b 8 = a) (end_ : readLE m (b + 8#64) 8 = a + word n) (short : n ≤ 520)
    (from_ : n ≠ 0 → UserSpan p.readable a 1) (into : n ≠ 0 → UserSpan p.writable c 1) :
    CheckedArrives p ⟨coreAMD64StackPushBase + 95, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes [(place, 24)] m heap ∧ readLE heap place 8 = c ∧
      readLE heap (place + 16#64) 8 = c + word n ∧
      if n ≤ 1 then t.pc = coreAMD64StackPushBase + 150 ∧ t.regs 4 = r 4 ∧ t.fsBase = fs ∧
        (∀ j ∈ calleeSaved, t.regs j = copyRegs g place vec (word n) (c + word n) j) ∧
        t.regs 1 = c ∧ t.mem = if n = 0 then heap else storeLE 1 heap c (readLE heap a 1)
      else Calling (sp + 18446744073709551520#64) fs (copyRegs g place vec (word n) (c + word n))
          heap (HeapService.move).base (coreAMD64StackPushBase + 147) t ∧
        t.regs 7 = c ∧ t.regs 6 = a ∧ t.regs 2 = word n) := by
  have linked := (helpers .push).1
  have ex := (helpers .push).2
  simp only [Helper.base, Helper.image] at linked ex
  have w16 : UserSpan p.writable (place + 16#64) 8 := write.field 16 8 (by decide)
  have w0 : UserSpan p.writable place 16 := by simpa using write.field 0 16 (by decide)
  have s8 : UserSpan p.readable (b + 8#64) 8 := source.field 8 8 (by decide)
  have s0 : UserSpan p.readable b 8 := by simpa using source.field 0 8 (by decide)
  rw [calleeSaved_all] at kept
  obtain ⟨r3, r5, r12, r13, r14, r15⟩ := kept
  simp only [copyRegs, put_apply, Nat.reduceEqDiff, ↓reduceIte] at r3 r5 r12 r13 r14 r15
  have sum : word n + c = c + word n := BitVec.add_comm _ _
  have start0 (h : Memory) (v : Word) : readLE (storeLE 8 h place v) b 8 = readLE h b 8 := by
    simpa using otherFirst (m := h) (v := v) (k := 8) (n := 8) apart 0 (by decide) (by decide)
  have start8 (h : Memory) (v : Word) :
      readLE (storeLE 8 h place v) (b + 8#64) 8 = readLE h (b + 8#64) 8 := by
    simpa using otherField (m := h) (v := v) (k := 8) (n := 8) apart 0 8 (by decide) (by decide)
  x86_steps 3 linked ex room [top, block, r3, r5, r12, r13, sum, begin_, end_,
    otherField apart, otherFirst apart, start0, start8, Counts.span, Counts.distance]
  have value := Counts.value (n := n) (by omega)
  have cond : decide ((word n).toInt ≤ (1#64 : Word).toInt) = decide (n ≤ 1) := by
    rw [BitVec.toInt_eq_toNat_of_lt (by omega), value]
    have : (1#64 : Word).toInt = 1 := by decide
    exact decide_eq_decide.mpr (by omega)
  have built : Changes [(place, 24)] m (storeLE 8 (storeLE 8 (storeLE 8 m (place + 16#64)
      (c + word n)) place c) (place + 8#64) c) := by field_changes
  have one : readLE (storeLE 8 (storeLE 8 (storeLE 8 m (place + 16#64) (c + word n)) place c)
      (place + 8#64) c) place 8 = c := by x86_norm [BitVec.add_zero]
  have two : readLE (storeLE 8 (storeLE 8 (storeLE 8 m (place + 16#64) (c + word n)) place c)
      (place + 8#64) c) (place + 16#64) 8 = c + word n := by x86_norm [BitVec.add_zero]
  rw [cond]
  by_cases few : n ≤ 1
  · simp only [few, decide_true, ↓reduceIte]
    by_cases none : n = 0
    · have no : (word n == 1#64) = false := by rw [none]; decide
      x86_steps 1 linked ex room [no, Bool.not_false, ↓reduceIte] 150
      refine ⟨by dsimp only; decide, _, .refl, _, built, one, two, rfl, by simp [put_apply, top],
        rfl, ?_, by simp [put_apply, block], by simp [none]⟩
      simp [calleeSaved, put_apply, copyRegs, r3, r5, r14, r15]
    · have yes : (word n == 1#64) = true := by rw [show n = 1 by omega]; decide
      have from1 := from_ none
      have into1 := into none
      x86_steps 3 linked ex room [block, yes, Bool.not_true, Bool.false_eq_true, ↓reduceIte] 150
      refine ⟨by dsimp only; decide, _, .refl, _, built, one, two, rfl, by simp [put_apply, top],
        rfl, ?_, by simp [put_apply, block], by simp [none]⟩
      simp [calleeSaved, put_apply, copyRegs, r3, r5, r14, r15]
  · simp only [few, decide_false, Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 linked ex room [top, block]
    refine ⟨by dsimp only; decide, _, .refl, _, built, one, two, ⟨?_, rfl, ?_, ?_, ?_⟩, rfl, rfl,
      rfl⟩
    · dsimp only [HeapService.base]; decide
    · rw [linkSlot_eq, BitVec.add_assoc]
      rfl
    · rw [linkSlot_eq, BitVec.add_assoc]
      rfl
    · simp [calleeSaved, put_apply, copyRegs, r3, r5, r14, r15]

/-- memmove returns the block. -/
theorem pushBackCopy (helpers : StackHelpers p m) :
    CheckedArrives p ⟨coreAMD64StackPushBase + 147, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64StackPushBase + 150 ∧ t.fsBase = fs ∧ t.regs = put r 1 (r 0) ∧
      t.mem = m) := by
  have linked := (helpers .push).1
  have ex := (helpers .push).2
  simp only [Helper.base, Helper.image] at linked ex
  x86_steps 1 linked ex ex [] 150
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

/-- The header gets the end of the contents, and the stack gets its new end. -/
theorem pushDoneCopy (helpers : StackHelpers p m)
    (kept : ∀ j ∈ calleeSaved, r j = copyRegs g place vec (word n) x j) (block : r 1 = c)
    (read : UserSpan p.readable vec 24) (writeVec : UserSpan p.writable vec 24)
    (last : readLE m (vec + 8#64) 8 = place) (write : UserSpan p.writable place 24)
    (apart : DisjointRead place 24 vec 24) (apart' : DisjointRead vec 24 place 24) :
    CheckedArrives p ⟨coreAMD64StackPushBase + 150, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64StackPushBase + 162 ∧ t.fsBase = fs ∧ t.regs 4 = r 4 ∧
      Changes [(place + 8#64, 8), (vec + 8#64, 8)] m t.mem ∧
      readLE t.mem place 8 = readLE m place 8 ∧
      readLE t.mem (place + 16#64) 8 = readLE m (place + 16#64) 8 ∧
      readLE t.mem (place + 8#64) 8 = c + word n ∧
      readLE t.mem (vec + 8#64) 8 = place + 24#64) := by
  have linked := (helpers .push).1
  have ex := (helpers .push).2
  simp only [Helper.base, Helper.image] at linked ex
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have v8 : UserSpan p.writable (vec + 8#64) 8 := writeVec.field 8 8 (by decide)
  have w8 : UserSpan p.writable (place + 8#64) 8 := write.field 8 8 (by decide)
  rw [calleeSaved_all] at kept
  obtain ⟨r3, r5, r12, -, -, -⟩ := kept
  simp only [copyRegs, put_apply, Nat.reduceEqDiff, ↓reduceIte] at r3 r5 r12
  x86_steps 2 linked ex read [block, r3, r5, r12, last, otherField apart] 162
  refine ⟨⟨r8, v8⟩, by dsimp only; decide, _, .refl, rfl, rfl, rfl, ?_, ?_, ?_, ?_,
    StackReads.eight _ _ _⟩
  · exact (Changes.store List.mem_cons_self (off := 0) (by decide) (by simp) _ _).trans
      (.store (List.mem_cons_of_mem _ List.mem_cons_self) (off := 0) (by decide) (by simp) _ _)
  · exact (otherFirst apart' _ (by decide) (by decide)).trans (StackReads.topSkips _ (by decide))
  · exact (otherField apart' _ _ (by decide) (by decide)).trans (StackReads.skip _ _ (by decide))
  · exact (otherField apart' _ _ (by decide) (by decide)).trans (StackReads.eight _ _ _)

end BtcLean.Impl.ISA.X86.Interpreter
