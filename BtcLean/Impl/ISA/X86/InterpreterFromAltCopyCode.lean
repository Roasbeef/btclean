import BtcLean.Impl.ISA.X86.InterpreterDupPushCode
import BtcLean.Impl.ISA.X86.InterpreterSlice

/-!
  # The copy of OP_FROMALTSTACK in place on x86-64

  The new header on the main stack is cleared, gets a block with room for the
  contents, and then the contents. The end of the main stack moves last.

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

private def mainRaw := isa_region coreAMD64EvalScript 4534 157
private def nullRaw := isa_region coreAMD64EvalScript 8477 7
private def byteRaw := isa_region coreAMD64EvalScript 9961 16

private def mainCode := mainRaw.val
private def nullCode := nullRaw.val
private def byteCode := byteRaw.val

private def mainPart : Slice := ⟨4534, mainCode, _, by decide +kernel, mainRaw.property⟩
private def nullPart : Slice := ⟨8477, nullCode, _, by decide +kernel, nullRaw.property⟩
private def bytePart : Slice := ⟨9961, byteCode, _, by decide +kernel, byteRaw.property⟩

variable {p : Permissions} {m : Memory} {fs sp vec head place stop altLo altHi a b : Word}
  {r : Nat → Word} {f : Flags} {n : Nat}

/-- With room the handler clears the new header. A nonempty element needs a
block. -/
theorem fromAltBlank (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (r0 : r 0 = vec) (at_ : r 3 = place) (from_ : r 13 = head)
    (readVec : UserSpan p.readable vec 24) (cap : readLE m (vec + 16#64) 8 = stop)
    (some : place ≠ stop) (write : UserSpan p.writable place 24)
    (source : UserSpan p.readable head 24) (begin_ : readLE m head 8 = a)
    (end_ : readLE m (head + 8#64) 8 = a + word n) (short : n ≤ 520) :
    CheckedArrives p ⟨evalEntry + 4534, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes [(place, 24)] m heap ∧
      if n = 0 then t.pc = evalEntry + 4607 ∧ t.fsBase = fs ∧ t.regs 7 = 0 ∧
        t.regs 14 = word n ∧ (∀ j ∈ [1, 3, 4, 5, 12, 13, 15], t.regs j = r j) ∧ t.mem = heap
      else Calling sp fs (put r 14 (word n)) heap (HeapService.new).base (evalEntry + 4590) t ∧
        t.regs 7 = word n) := by
  have whole := linked
  have r16 : UserSpan p.readable (vec + 16#64) 8 := readVec.field 16 8 (by decide)
  have w16 : UserSpan p.writable (place + 16#64) 8 := write.field 16 8 (by decide)
  have w0 : UserSpan p.writable place 16 := by simpa using write.field 0 16 (by decide)
  have s8 : UserSpan p.readable (head + 8#64) 8 := source.field 8 8 (by decide)
  have s0 : UserSpan p.readable head 8 := by simpa using source.field 0 8 (by decide)
  have differ : (place == stop) = false := by simpa using some
  have built : Changes [(place, 24)] m (storeLE 8 (storeLE 8 (storeLE 8 m (place + 16#64) 0#64)
      place 0#64) (place + 8#64) 0#64) := by field_changes
  refine enterSlice mainPart mainCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex room [r0, at_, from_, cap, differ, begin_, end_, Counts.span,
    Counts.distance, Bool.false_eq_true, ↓reduceIte]
  by_cases none : n = 0
  · subst none
    simp only [↓reduceIte]
    x86_steps 1 code ex room [beq_self_eq_true, ↓reduceIte]
    refine enterSlice nullPart nullCode 0 (whole.changes built
      (List.forall_mem_singleton.mpr write)) rfl (by decide) fun code ex => ?_
    x86_steps 1 code ex room []
    exact ⟨by dsimp only; decide, _, .refl, _, built, by dsimp only; decide, rfl, rfl, rfl,
      by simp [put_apply], rfl⟩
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

/-- After the request both ends of the alternative stack are read again. -/
theorem fromAltBlock (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64) (alt : readLE m (sp + 320#64) 8 = altLo)
    (altEnd : readLE m (sp + 328#64) 8 = altHi) :
    CheckedArrives p ⟨evalEntry + 4590, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 4607 ∧ t.fsBase = fs ∧
      t.regs = put (put (put r 1 altHi) 15 altLo) 7 (r 0) ∧ t.mem = m) := by
  refine enterSlice mainPart mainCode 56 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [frame, alt, altEnd] 73
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl⟩

/-- The new block goes into the header. An empty element and a single byte
need no call. -/
theorem fromAltFill (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (at_ : r 3 = place) (from_ : r 13 = head)
    (block : r 7 = b) (size : r 14 = word n) (altEnd : r 1 = altHi)
    (write : UserSpan p.writable place 24)
    (source : UserSpan p.readable head 24) (apart : Apart (place, 24) (head, 24))
    (begin_ : readLE m head 8 = a) (end_ : readLE m (head + 8#64) 8 = a + word n)
    (short : n ≤ 520) (read : 0 < n → UserSpan p.readable a 1)
    (into : 0 < n → UserSpan p.writable b 1) :
    CheckedArrives p ⟨evalEntry + 4607, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes [(place, 24)] m heap ∧ readLE heap place 8 = b ∧
      readLE heap (place + 16#64) 8 = b + word n ∧
      if n ≤ 1 then t.pc = evalEntry + 4672 ∧ t.fsBase = fs ∧ t.regs 7 = b ∧
        t.regs 13 = word n ∧ (∀ j ∈ [1, 3, 4, 5, 12, 15], t.regs j = r j) ∧
        t.mem = if n = 0 then heap else storeLE 1 heap b (readLE heap a 1)
      else Calling sp fs (put (put r 14 (b + word n)) 13 (word n))
          (storeLE 8 heap (sp + 56#64) altHi) (HeapService.move).base (evalEntry + 4662) t ∧
        t.regs 7 = b ∧ t.regs 6 = a ∧ t.regs 2 = word n) := by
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
  refine enterSlice mainPart mainCode 73 linked rfl (by decide) fun code ex => ?_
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
      refine ⟨by dsimp only; decide, _, .refl, _, built, ?_, ?_, by dsimp only; decide, rfl,
        block, rfl, ?_, ?_⟩
      · x86_norm [at_]
      · x86_norm [at_]
      · simp [put_apply]
      · rw [show b + word 0 = b from BitVec.add_zero b]
    · obtain rfl : n = 1 := by omega
      have test : (!word 1 == 1#64) = false := by decide
      have load := read (by decide)
      have store := into (by decide)
      x86_steps 3 code ex room [test, block, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by dsimp only; decide, _, .refl, _, built, ?_, ?_, by dsimp only; decide, rfl,
        block, rfl, ?_, rfl⟩
      · x86_norm [at_]
      · x86_norm [at_]
      · simp [put_apply]
  · simp only [few, decide_false, Bool.false_eq_true, ↓reduceIte]
    x86_steps 2 code ex room [top, frame, block, altEnd]
    refine ⟨by dsimp only; decide, _, .refl, _, built, ?_, ?_, ⟨?_, rfl,
      by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl,
      by simp [calleeSaved, put_apply]⟩, block, rfl, rfl⟩
    · x86_norm [at_]
    · x86_norm [at_]
    · dsimp only [HeapService.base]; decide

/-- memmove returns the start of the copy. The end of the alternative stack
is taken from the frame. -/
theorem fromAltCopied (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64) (altEnd : readLE m (sp + 56#64) 8 = altHi) :
    CheckedArrives p ⟨evalEntry + 4662, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 4672 ∧ t.fsBase = fs ∧ t.regs = put (put r 1 altHi) 7 (r 0) ∧
      t.mem = m) := by
  refine enterSlice mainPart mainCode 128 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [frame, altEnd] 138
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl⟩

/-- The end of the element and the end of the main stack are stored. -/
theorem fromAltPublish (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64) (at_ : r 3 = place) (block : r 7 = b) (size : r 13 = word n)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (readVec : UserSpan p.readable vec 24)
    (writeVec : UserSpan p.writable vec 24) (last : readLE m (vec + 8#64) 8 = place)
    (write : UserSpan p.writable place 24) (apart : Apart (place, 24) (vec, 24)) :
    CheckedArrives p ⟨evalEntry + 4672, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 4691 ∧ t.fsBase = fs ∧ (∀ j, j ≠ 0 → j ≠ 7 → t.regs j = r j) ∧
      Changes [(place, 24), (vec + 8#64, 8)] m t.mem ∧
      readLE t.mem place 8 = readLE m place 8 ∧ readLE t.mem (place + 8#64) 8 = b + word n ∧
      readLE t.mem (place + 16#64) 8 = readLE m (place + 16#64) 8 ∧
      readLE t.mem (vec + 8#64) 8 = place + 24#64) := by
  have w8 : UserSpan p.writable (place + 8#64) 8 := write.field 8 8 (by decide)
  have v8 : UserSpan p.writable (vec + 8#64) 8 := writeVec.field 8 8 (by decide)
  have r8 : UserSpan p.readable (vec + 8#64) 8 := readVec.field 8 8 (by decide)
  have field : (8#64 : Word).toNat + 8 ≤ 24 := by decide
  have keep : Changes [(place, 24)] m (storeLE 8 m (place + 8#64) (b + word n)) :=
    .store List.mem_cons_self (off := 8) (by decide) rfl _ _
  have last' := (keep.read (Clear.apart (r := (vec + 8#64, 8)) (List.forall_mem_singleton.mpr
    (apart.mono_right (Part.at_ (s := (vec, 24)) 8#64 8 field))))).trans last
  refine enterSlice mainPart mainCode 138 linked rfl (by decide) fun code ex => ?_
  x86_steps 2 code ex room [frame, at_, block, size, vecAt, last'] 157
  have gap' : DisjointRead vec 24 place 24 := apart.symm.reads
  have behind := gap'.storeField 8 8 (by decide)
  have h0 : DisjointRead (vec + 8#64) 8 place 8 := by simpa using behind.field 0 8 (by decide)
  have h8 := behind.field 8 8 (by decide)
  have h16 := behind.field 16 8 (by decide)
  refine ⟨⟨r8, v8⟩, by dsimp only; decide, _, .refl, by dsimp only; decide, rfl,
    fun j n0 n7 => by simp [put_apply, n0, n7],
    (Changes.store List.mem_cons_self (off := 8) (by decide) rfl _ _).trans
      (.store (List.mem_cons_of_mem _ List.mem_cons_self) (off := 0) (by decide) (by simp) _ _),
    ?_, ?_, ?_, ?_⟩
  · x86_norm [h0.read_store]
  · x86_norm [h8.read_store]
  · x86_norm [h16.read_store]
  · x86_norm [at_]

end BtcLean.Impl.ISA.X86.Interpreter
