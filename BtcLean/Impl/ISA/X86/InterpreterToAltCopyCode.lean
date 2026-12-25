import BtcLean.Impl.ISA.X86.InterpreterDupPushCode
import BtcLean.Impl.ISA.X86.InterpreterSlice

/-!
  # The copy of OP_TOALTSTACK in place on x86-64

  The new header is cleared, gets a block with room for the contents, and
  then the contents. The end of the alternative stack moves last.

  Checked claims:
  * The machine steps between the calls, for an empty element, for one byte
    and for more bytes.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

private def mainRaw := isa_region coreAMD64EvalScript 4311 141
private def nullRaw := isa_region coreAMD64EvalScript 8437 10
private def byteRaw := isa_region coreAMD64EvalScript 9915 16

private def mainCode := mainRaw.val
private def nullCode := nullRaw.val
private def byteCode := byteRaw.val

private def mainPart : Slice := ⟨4311, mainCode, _, by decide +kernel, mainRaw.property⟩
private def nullPart : Slice := ⟨8437, nullCode, _, by decide +kernel, nullRaw.property⟩
private def bytePart : Slice := ⟨9915, byteCode, _, by decide +kernel, byteRaw.property⟩

variable {p : Permissions} {m : Memory} {fs sp head place stop a b : Word}
  {r : Nat → Word} {f : Flags} {n : Nat}

/-- With room the handler clears the new header. A nonempty element needs a
block. -/
theorem toAltBlank (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (at_ : r 3 = place) (from_ : r 13 = head)
    (cap : readLE m (sp + 336#64) 8 = stop) (some : place ≠ stop)
    (write : UserSpan p.writable place 24) (source : UserSpan p.readable head 24)
    (begin_ : readLE m head 8 = a)
    (end_ : readLE m (head + 8#64) 8 = a + word n) (short : n ≤ 520) :
    CheckedArrives p ⟨evalEntry + 4311, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes [(place, 24)] m heap ∧
      if n = 0 then t.pc = evalEntry + 4380 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧
        (∀ j ∈ calleeSaved, t.regs j = put (put r 14 0) 15 place j) ∧ t.regs 1 = 0 ∧ t.mem = heap
      else Calling sp fs (put r 14 (word n)) heap (HeapService.new).base (evalEntry + 4370) t ∧
        t.regs 7 = word n) := by
  have whole := linked
  have w16 : UserSpan p.writable (place + 16#64) 8 := write.field 16 8 (by decide)
  have w0 : UserSpan p.writable place 16 := by simpa using write.field 0 16 (by decide)
  have s8 : UserSpan p.readable (head + 8#64) 8 := source.field 8 8 (by decide)
  have s0 : UserSpan p.readable head 8 := by simpa using source.field 0 8 (by decide)
  have differ : (place == stop) = false := by simpa using some
  have built : Changes [(place, 24)] m (storeLE 8 (storeLE 8 (storeLE 8 m (place + 16#64) 0#64)
      place 0#64) (place + 8#64) 0#64) := by field_changes
  refine enterSlice mainPart mainCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex room [frame, at_, from_, cap, differ, begin_, end_, Counts.span,
    Counts.distance, Bool.false_eq_true, ↓reduceIte]
  by_cases none : n = 0
  · subst none
    simp only [↓reduceIte]
    x86_steps 1 code ex room [beq_self_eq_true, ↓reduceIte]
    refine enterSlice nullPart nullCode 0 (whole.changes built
      (List.forall_mem_singleton.mpr write)) rfl (by decide) fun code ex => ?_
    x86_steps 1 code ex room []
    exact ⟨by dsimp only; decide, _, .refl, _, built, by dsimp only; decide, rfl, top, by
      rw [calleeSaved_all]
      simp [put_apply, at_, word], rfl, rfl⟩
  · simp only [none, ↓reduceIte]
    have pos : 0 < n := by omega
    have more := Counts.differ a (n := n) pos (by omega)
    have sign : decide ((word n).toInt < 0) = false := by
      rw [BitVec.toInt_eq_toNat_of_lt (by rw [Counts.value (by omega)]; omega),
        Counts.value (by omega)]
      exact decide_eq_false (by omega)
    x86_steps 1 code ex room [more, Bool.false_eq_true, ↓reduceIte]
    x86_steps 2 code ex room [top, sign, Counts.distance, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, _, built, ⟨by dsimp only [HeapService.base]; decide,
      rfl, by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl,
      by simp [calleeSaved, put_apply]⟩, rfl⟩

/-- The new block goes into the header. An empty element and a single byte
need no call. -/
theorem toAltFill (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (at_ : r 3 = place) (from_ : r 13 = head) (block : r 1 = b)
    (size : r 14 = word n) (write : UserSpan p.writable place 24)
    (source : UserSpan p.readable head 24) (apart : Apart (place, 24) (head, 24))
    (begin_ : readLE m head 8 = a) (end_ : readLE m (head + 8#64) 8 = a + word n)
    (short : n ≤ 520) (read : 0 < n → UserSpan p.readable a 1)
    (into : 0 < n → UserSpan p.writable b 1) :
    CheckedArrives p ⟨evalEntry + 4380, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes [(place, 24)] m heap ∧ readLE heap place 8 = b ∧
      readLE heap (place + 16#64) 8 = b + word n ∧
      if n ≤ 1 then t.pc = evalEntry + 4434 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧
        (∀ j ∈ calleeSaved, t.regs j = put (put r 14 (b + word n)) 13 (word n) j) ∧
        t.regs 1 = b ∧ t.mem = if n = 0 then heap else storeLE 1 heap b (readLE heap a 1)
      else Calling sp fs (put (put r 14 (b + word n)) 13 (word n)) heap (HeapService.move).base
          (evalEntry + 4431) t ∧ t.regs 7 = b ∧ t.regs 6 = a ∧ t.regs 2 = word n) := by
  have whole := linked
  have w16 : UserSpan p.writable (place + 16#64) 8 := write.field 16 8 (by decide)
  have w0 : UserSpan p.writable place 16 := by simpa using write.field 0 16 (by decide)
  have s8 : UserSpan p.readable (head + 8#64) 8 := source.field 8 8 (by decide)
  have s0 : UserSpan p.readable head 8 := by simpa using source.field 0 8 (by decide)
  have cond : decide ((word n).toInt ≤ (1#64 : Word).toInt) = decide (n ≤ 1) := by
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [Counts.value (by omega)]; omega),
      Counts.value (by omega)]
    have : (1#64 : Word).toInt = 1 := by decide
    exact decide_eq_decide.mpr (by omega)
  have built : Changes [(place, 24)] m (storeLE 8 (storeLE 8 (storeLE 8 m (place + 16#64)
      (b + word n)) place b) (place + 8#64) b) := by field_changes
  have clear : Clear [(place, 24)] head 24 := Clear.apart (r := (head, 24))
    (List.forall_mem_singleton.mpr apart)
  have begin' := (built.read (by simpa using clear.field 0 8 (by decide))).trans begin_
  have end' := (built.read (clear.field 8 8 (by decide))).trans end_
  refine enterSlice mainPart mainCode 69 linked rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex room [at_, from_, block, size, BitVec.add_comm (word n) b, begin', end',
    Counts.distance, Counts.span, cond]
  have now := whole.changes built (List.forall_mem_singleton.mpr write)
  by_cases few : n ≤ 1
  · simp only [few, decide_true, ↓reduceIte]
    refine enterSlice bytePart byteCode 0 now rfl (by decide) fun code ex => ?_
    by_cases none : n = 0
    · subst none
      have test : (!word 0 == 1#64) = true := by decide
      x86_steps 1 code ex room [test, ↓reduceIte]
      refine ⟨by dsimp only; decide, _, .refl, _, built, ?_, ?_, by dsimp only; decide, rfl, top,
        ?_, block, ?_⟩
      · x86_norm [at_]
      · x86_norm [at_]
      · simp [calleeSaved, put_apply, word]
      · rw [show b + word 0 = b from BitVec.add_zero b]
    · obtain rfl : n = 1 := by omega
      have test : (!word 1 == 1#64) = false := by decide
      have load := read (by decide)
      have store := into (by decide)
      x86_steps 3 code ex room [test, block, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by dsimp only; decide, _, .refl, _, built, ?_, ?_, by dsimp only; decide, rfl, top,
        ?_, block, rfl⟩
      · x86_norm [at_]
      · x86_norm [at_]
      · simp [calleeSaved, put_apply]
  · simp only [few, decide_false, Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 code ex room [top, block]
    refine ⟨by dsimp only; decide, _, .refl, _, built, ?_, ?_, ⟨?_, rfl,
      by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl,
      by simp [calleeSaved, put_apply]⟩, rfl, rfl, rfl⟩
    · x86_norm [at_]
    · x86_norm [at_]
    · dsimp only [HeapService.base]; decide

/-- After the request the end of the alternative stack is read again. -/
theorem toAltBlock (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64) (altEnd : readLE m (sp + 328#64) 8 = place) :
    CheckedArrives p ⟨evalEntry + 4370, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 4380 ∧ t.fsBase = fs ∧ t.regs = put (put r 15 place) 1 (r 0) ∧
      t.mem = m) := by
  refine enterSlice mainPart mainCode 59 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [frame, altEnd] 69
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl⟩

/-- memmove returns the start of the copy. -/
theorem toAltCopied (linked : Linked p m) :
    CheckedArrives p ⟨evalEntry + 4431, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 4434 ∧ t.fsBase = fs ∧ t.regs = put r 1 (r 0) ∧ t.mem = m) := by
  refine enterSlice mainPart mainCode 120 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex linked [] 123
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl⟩

/-- The end of the element and the end of the alternative stack are
stored. -/
theorem toAltPublish (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (at_ : r 3 = place) (ended : r 15 = place)
    (block : r 1 = b) (size : r 13 = word n) (write : UserSpan p.writable place 24)
    (away : Apart (place, 24) (sp - BitVec.ofNat 64 65760, 67616)) :
    CheckedArrives p ⟨evalEntry + 4434, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 4452 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840#64 ∧
      t.regs 12 = r 12 ∧ Changes [(place, 24), (sp + 328#64, 8)] m t.mem ∧
      readLE t.mem place 8 = readLE m place 8 ∧ readLE t.mem (place + 8#64) 8 = b + word n ∧
      readLE t.mem (place + 16#64) 8 = readLE m (place + 16#64) 8 ∧
      readLE t.mem (sp + 328#64) 8 = place + 24#64) := by
  have w8 : UserSpan p.writable (place + 8#64) 8 := write.field 8 8 (by decide)
  have far : DisjointRead place 24 (sp - BitVec.ofNat 64 65760) 67616 := away.reads
  refine enterSlice mainPart mainCode 123 linked rfl (by decide) fun code ex => ?_
  x86_steps 2 code ex room [top, frame, at_, ended, block, size] 141
  have low : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 place 24 := away.symm.reads
  have p0 : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 place 8 := by
    simpa using low.field 0 8 (by decide)
  have p8 := low.field 8 8 (by decide)
  have p16 := low.field 16 8 (by decide)
  have slot : (sp + 328#64, 8) ∈ [(place, 24), (sp + 328#64, 8)] := by simp
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl,
    (Changes.store List.mem_cons_self (off := 8) (by decide) rfl _ _).trans
      (.store slot (off := 0) (by decide) (by simp) _ _), ?_, ?_, ?_, ?_⟩
  · x86_norm [StackReads.foreign p0]
  · x86_norm [StackReads.foreign p8]
  · x86_norm [StackReads.foreign p16]
  · x86_norm [at_]

end BtcLean.Impl.ISA.X86.Interpreter
