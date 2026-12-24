import BtcLean.Impl.ISA.X86.InterpreterDupCode

/-!
  # The second half of DUP on x86-64

  A stack with room gets the new header in place. A full stack grows
  through the shared insertion. The temporary vector is released at the end.

  Checked claims:
  * The machine steps before and after each call.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp vec out place stop a b : Word} {r : Nat → Word}
  {f : Flags} {n count : Nat}

/-- The end pointer lies in the header of the stack. -/
theorem vecField (vec : Word) : Part (vec + 8#64, 8) (vec, 24) := by
  have fits : (8#64 : Word).toNat + 8 ≤ 24 := by decide
  exact Part.at_ (s := (vec, 24)) 8#64 8 fits

/-- A stack with room gets an empty header first. A nonempty element needs
another block. -/
theorem dupRoom (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (size : r 14 = word n)
    (at_ : r 3 = place) (cap : r 7 = stop) (some : place ≠ stop)
    (write : UserSpan p.writable place 24) :
    CheckedArrives p ⟨evalEntry + 6841, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes [(place, 24)] m heap ∧
      Calling sp fs (put r 13 (sp + 736#64)) heap (HeapService.new).base (evalEntry + 8551) t ∧
      t.regs 7 = word n) := by
  have full := linked
  have ex := (linked.piece .dup).2
  replace linked := (linked.piece .dup).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 6841 = Piece.dup.base + 185 by decide]
  have w16 : UserSpan p.writable (place + 16#64) 8 := write.field 16 8 (by decide)
  have w0 : UserSpan p.writable place 16 := by simpa using write.field 0 16 (by decide)
  have differ : (place == stop) = false := by simpa using some
  x86_steps 1 linked ex room [top, frame, size, at_, cap, differ, Bool.not_false, ↓reduceIte]
  refine enterPiece .tail 505 full (by decide) fun code exT => ?_
  simp only [Piece.image] at code exT
  x86_steps 2 code exT room [top, frame, size, at_, cap]
  have built : Changes [(place, 24)] m (storeLE 8 (storeLE 8 (storeLE 8 m (place + 16#64) 0#64)
      place 0#64) (place + 8#64) 0#64) := by field_changes
  x86_steps 1 code exT room [top]
  refine ⟨by dsimp only; decide, _, .refl, _, built, ⟨by dsimp only [HeapService.base]; decide,
    rfl, by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl,
    by simp [calleeSaved, put_apply]⟩, rfl⟩

/-- Memory after the header of the empty copy has been cleared three times. -/
def blank (m : Memory) (place : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (place + 16#64)
    0#64) place 0#64) (place + 8#64) 0#64) (place + 16#64) 0#64) place 0#64) (place + 8#64) 0#64)
    (place + 8#64) 0#64

/-- The whole header is zero. -/
theorem blank_zero (m : Memory) (place : Word) : readLE (blank m place) place 8 = 0#64 ∧
    readLE (blank m place) (place + 8#64) 8 = 0#64 ∧
    readLE (blank m place) (place + 16#64) 8 = 0#64 := by
  unfold blank
  refine ⟨?_, ?_, ?_⟩ <;> x86_norm [BitVec.add_zero]

/-- Only the header has changed. -/
theorem blank_changes : Changes [(place, 24)] m (blank m place) := by
  unfold blank
  field_changes

/-- The new header and the end of the stack after an empty push. -/
theorem blank_pushed (apart : Apart (place, 24) (vec, 24)) :
    Changes [(place, 24), (vec + 8#64, 8)] m
        (storeLE 8 (blank m place) (vec + 8#64) (place + 24#64)) ∧
      readLE (storeLE 8 (blank m place) (vec + 8#64) (place + 24#64)) place 8 = 0 ∧
      readLE (storeLE 8 (blank m place) (vec + 8#64) (place + 24#64)) (place + 8#64) 8 = 0 ∧
      readLE (storeLE 8 (blank m place) (vec + 8#64) (place + 24#64)) (place + 16#64) 8 = 0 ∧
      readLE (storeLE 8 (blank m place) (vec + 8#64) (place + 24#64)) (vec + 8#64) 8 =
        place + 24#64 := by
  have slot : (vec + 8#64, 8) ∈ [(place, 24), (vec + 8#64, 8)] := by simp
  obtain ⟨z0, z8, z16⟩ := blank_zero m place
  have gap' : DisjointRead vec 24 place 24 := apart.symm.reads
  have h8 : DisjointRead (vec + 8#64) 8 (place + 8#64) 8 :=
    (gap'.storeField 8 8 (by decide)).field 8 8 (by decide)
  have h0 : DisjointRead (vec + 8#64) 8 place 8 := by
    simpa using (gap'.storeField 8 8 (by decide)).field 0 8 (by decide)
  have h16 : DisjointRead (vec + 8#64) 8 (place + 16#64) 8 :=
    (gap'.storeField 8 8 (by decide)).field 16 8 (by decide)
  exact ⟨(Changes.wider blank_changes).trans (.store slot (off := 0) (by decide) (by simp) _ _),
    (h0.read_store _ _).trans z0, (h8.read_store _ _).trans z8, (h16.read_store _ _).trans z16,
    StackReads.eight _ _ _⟩

/-- The copy of an empty element needs no block. -/
theorem dupEmpty (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (size : r 14 = 0#64) (zero : r 0 = 0#64)
    (at_ : r 3 = place) (cap : r 7 = stop) (some : place ≠ stop)
    (write : UserSpan p.writable place 24)
    (away : Apart (place, 24) (sp - BitVec.ofNat 64 65760, 67616))
    (apart : Apart (place, 24) (vec, 24))
    (vecAt : readLE m (sp + 160#64) 8 = vec)
    (read : UserSpan p.readable vec 24) (writeVec : UserSpan p.writable vec 24)
    (last : readLE m (vec + 8#64) 8 = place)
    (begin_ : readLE m (sp + 736#64) 8 = 0#64) (end_ : readLE m (sp + 744#64) 8 = 0#64) :
    CheckedArrives p ⟨evalEntry + 9697, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 638 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = r 5 ∧
      t.regs 12 = r 12 ∧ Changes [(place, 24), (vec + 8#64, 8)] m t.mem ∧
      readLE t.mem place 8 = 0 ∧ readLE t.mem (place + 8#64) 8 = 0 ∧
      readLE t.mem (place + 16#64) 8 = 0 ∧ readLE t.mem (vec + 8#64) 8 = place + 24#64) := by
  have full := linked
  have ex := (linked.piece .mid).2
  replace linked := (linked.piece .mid).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 9697 = Piece.mid.base + 34 by decide]
  have w16 : UserSpan p.writable (place + 16#64) 8 := write.field 16 8 (by decide)
  have w8 : UserSpan p.writable (place + 8#64) 8 := write.field 8 8 (by decide)
  have w0 : UserSpan p.writable place 16 := by simpa using write.field 0 16 (by decide)
  have v8 : UserSpan p.writable (vec + 8#64) 8 := writeVec.field 8 8 (by decide)
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have far : DisjointRead place 24 (sp - BitVec.ofNat 64 65760) 67616 := away.reads
  have differ : (place == stop) = false := by simpa using some
  have few : decide ((0#64 : Word).toInt ≤ (1#64 : Word).toInt) = true := by decide
  x86_steps 3 linked ex room [top, frame, size, zero, at_, cap, differ, Bool.false_eq_true,
    ↓reduceIte, beq_self_eq_true]
  have built : Changes [(place, 24)] m (storeLE 8 (storeLE 8 (storeLE 8 m (place + 16#64) 0#64)
      place 0#64) (place + 8#64) 0#64) := by field_changes
  have now := full.changes built (List.forall_mem_singleton.mpr write)
  x86_steps 2 linked ex room [top, zero, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte]
  refine enterPiece .tail 538 now (by decide) fun code exT => ?_
  simp only [Piece.image] at code exT
  x86_steps 3 code exT room [top, frame, size, at_, begin_, end_, StackReads.beyond far, few,
    StackReads.beyondTop far, BitVec.reduceNeg, ↓reduceIte,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 by decide]
  have built : Changes [(place, 24)] m (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8
      (storeLE 8 m (place + 16#64) 0#64) place 0#64) (place + 8#64) 0#64) (place + 16#64) 0#64)
      place 0#64) (place + 8#64) 0#64) := by field_changes
  have now := full.changes built (List.forall_mem_singleton.mpr write)
  refine enterPiece .mid 217 now (by decide) fun code exT => ?_
  simp only [Piece.image] at code exT
  x86_steps 2 code exT room [top, frame, size, at_, vecAt, StackReads.beyond far,
    StackReads.beyondTop far, show ((0#64 : Word) == 1#64) = false by decide, Bool.false_eq_true,
    ↓reduceIte]
  have now := full.changes blank_changes (List.forall_mem_singleton.mpr write)
  have kept := (blank_changes.read (Clear.apart (r := (vec + 8#64, 8))
    (List.forall_mem_singleton.mpr (apart.mono_right (vecField vec))))).trans last
  refine enterPiece (m := blank m place) .mid 237 now (by decide) fun code exT => ?_
  simp only [Piece.image] at code exT
  x86_steps 1 code exT room [top, kept]
  have slot : (vec + 8#64, 8) ∈ [(place, 24), (vec + 8#64, 8)] := by simp
  have more : Changes [(place, 24), (vec + 8#64, 8)] m
      (storeLE 8 (blank m place) (vec + 8#64) (place + 24#64)) :=
    (Changes.wider blank_changes).trans (.store slot (off := 0) (by decide) (by simp) _ _)
  have later := full.changes more (List.forall_mem_cons.mpr
    ⟨write, List.forall_mem_singleton.mpr v8⟩)
  refine ⟨⟨r8, v8⟩, enterPiece .mid 242 later (by decide) fun code exT => ?_⟩
  simp only [Piece.image] at code exT
  x86_steps 1 code exT room [top]
  refine enterPiece .dup 226 later (by decide) fun code exT => ?_
  simp only [Piece.image] at code exT
  x86_steps 1 code exT room [top, beq_self_eq_true, ↓reduceIte]
  obtain ⟨z0, z8, z16⟩ := blank_zero m place
  have gap' : DisjointRead vec 24 place 24 := apart.symm.reads
  have h8 : DisjointRead (vec + 8#64) 8 (place + 8#64) 8 :=
    (gap'.storeField 8 8 (by decide)).field 8 8 (by decide)
  have h0 : DisjointRead (vec + 8#64) 8 place 8 := by
    simpa using (gap'.storeField 8 8 (by decide)).field 0 8 (by decide)
  have h16 : DisjointRead (vec + 8#64) 8 (place + 16#64) 8 :=
    (gap'.storeField 8 8 (by decide)).field 16 8 (by decide)
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame.symm ▸ rfl, rfl,
    kept ▸ more, (h0.read_store _ _).trans z0, (h8.read_store _ _).trans z8,
    (h16.read_store _ _).trans z16, by dsimp only; rw [StackReads.eight]⟩

/-- The new block goes into the header, and the copy starts. A single byte is
copied without a call. -/
theorem dupStore (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (at_ : r 3 = place) (size : r 14 = word n)
    (block : r 0 = b) (write : UserSpan p.writable place 24)
    (away : DisjointRead place 24 (sp - BitVec.ofNat 64 65760) 67616)
    (begin_ : readLE m (sp + 736#64) 8 = a) (end_ : readLE m (sp + 744#64) 8 = a + word n)
    (pos : 0 < n) (short : n ≤ 520) (from_ : UserSpan p.readable a 1)
    (into : UserSpan p.writable b 1) :
    CheckedArrives p ⟨evalEntry + 8551, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes [(place, 24)] m heap ∧ readLE heap place 8 = b ∧
      readLE heap (place + 16#64) 8 = b + word n ∧
      if n = 1 then t.pc = evalEntry + 8621 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧
        (∀ j ∈ calleeSaved, t.regs j = put r 13 a j) ∧ t.regs 1 = b + word n ∧
        t.mem = storeLE 1 heap b (readLE heap a 1)
      else Calling sp fs (put r 13 a) heap (HeapService.move).base (evalEntry + 8615) t ∧
        t.regs 7 = b ∧ t.regs 6 = a ∧ t.regs 2 = word n) := by
  have full := linked
  have ex := (linked.piece .tail).2
  replace linked := (linked.piece .tail).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 8551 = Piece.tail.base + 535 by decide]
  have w16 : UserSpan p.writable (place + 16#64) 8 := write.field 16 8 (by decide)
  have w0 : UserSpan p.writable place 16 := by simpa using write.field 0 16 (by decide)
  have cond : decide ((word n).toInt ≤ (1#64 : Word).toInt) = decide (n ≤ 1) := by
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [Counts.value (by omega)]; omega),
      Counts.value (by omega)]
    have : (1#64 : Word).toInt = 1 := by decide
    exact decide_eq_decide.mpr (by omega)
  x86_steps 3 linked ex room [top, frame, at_, size, block, begin_, end_, Counts.span,
    Counts.distance, cond, StackReads.beyond away, StackReads.beyondTop away]
  have built : Changes [(place, 24)] m (storeLE 8 (storeLE 8 (storeLE 8 m (place + 16#64)
      (b + word n)) place b) (place + 8#64) b) := by field_changes
  have now := full.changes built (List.forall_mem_singleton.mpr write)
  by_cases single : n = 1
  · subst single
    simp only [le_refl, decide_true, ↓reduceIte]
    refine enterPiece .mid 217 now (by decide) fun code exT => ?_
    simp only [Piece.image] at code exT
    x86_steps 3 code exT room [top, frame, word, beq_self_eq_true, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, _, built, ?_, ?_, by dsimp only; decide, rfl, top,
      ?_, rfl, rfl⟩
    · x86_norm [at_]
    · x86_norm [at_]
    · simp [calleeSaved, put_apply, size, word]
  · simp only [show ¬n ≤ 1 by omega, single, decide_false, Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 linked ex room [top]
    refine ⟨by dsimp only; decide, _, .refl, _, built, ?_, ?_, ⟨?_, rfl,
      by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl,
      by simp [calleeSaved, put_apply, size]⟩, rfl, rfl, rfl⟩
    · x86_norm [at_]
    · x86_norm [at_]
    · dsimp only [HeapService.base]; decide

/-- memmove returns the start of the copy. -/
theorem dupCopied (linked : Linked p m) :
    CheckedArrives p ⟨evalEntry + 8615, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 8621 ∧ t.fsBase = fs ∧ t.regs 1 = r 0 + r 14 ∧
      (∀ j, j ≠ 1 → t.regs j = r j) ∧ t.mem = m) := by
  have ex := (linked.piece .tail).2
  replace linked := (linked.piece .tail).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 8615 = Piece.tail.base + 599 by decide]
  x86_block linked 605
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, by simp [put_apply],
    fun j ne => by simp [put_apply, ne], rfl⟩

/-- The end of the element and the end of the stack are stored. The
temporary vector is released. -/
theorem dupPublish (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (at_ : r 3 = place)
    (block : r 1 = stop) (from_ : r 13 = a) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (read : UserSpan p.readable vec 24) (writeVec : UserSpan p.writable vec 24)
    (last : readLE m (vec + 8#64) 8 = place) (write : UserSpan p.writable place 24)
    (away : Apart (place, 24) (sp - BitVec.ofNat 64 65760, 67616))
    (awayVec : Apart (sp - BitVec.ofNat 64 65760, 67616) (vec, 24))
    (apart : Apart (place, 24) (vec, 24)) (hold : readLE m (sp + 752#64) 8 = a + word n) :
    CheckedArrives p ⟨evalEntry + 8621, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes ((place, 24) :: (vec + 8#64, 8) :: spots sp [(56#64, 8)]) m heap ∧
      readLE heap place 8 = readLE m place 8 ∧ readLE heap (place + 8#64) 8 = stop ∧
      readLE heap (place + 16#64) 8 = readLE m (place + 16#64) 8 ∧
      readLE heap (vec + 8#64) 8 = place + 24#64 ∧
      Calling sp fs r heap (HeapService.delete).base (evalEntry + 6909) t ∧
      t.regs 7 = a ∧ t.regs 6 = word n) := by
  have full := linked
  have far : DisjointRead place 24 (sp - BitVec.ofNat 64 65760) 67616 := away.reads
  have low : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 place 24 := away.symm.reads
  have lowVec : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 vec 24 := awayVec.reads
  have gap : DisjointRead place 24 vec 24 := apart.reads
  have gap' : DisjointRead vec 24 place 24 := apart.symm.reads
  have ex := (linked.piece .tail).2
  replace linked := (linked.piece .tail).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 8621 = Piece.tail.base + 605 by decide]
  have w8 : UserSpan p.writable (place + 8#64) 8 := write.field 8 8 (by decide)
  have v8 : UserSpan p.writable (vec + 8#64) 8 := writeVec.field 8 8 (by decide)
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have g8 : DisjointRead (place + 8#64) 8 (vec + 8#64) 8 :=
    (gap.storeField 8 8 (by decide)).field 8 8 (by decide)
  have s8 := lowVec.field 8 8 (by decide)
  x86_steps 3 linked ex room [top, frame, at_, block, from_, hold, vecAt, last, Counts.span,
    Counts.distance,
    StackReads.beyond far, StackReads.beyondTop far, g8.read_store, StackReads.foreign s8]
  have built : Changes ((place, 24) :: (vec + 8#64, 8) :: spots sp [(56#64, 8)]) m
      (storeLE 8 (storeLE 8 (storeLE 8 m (place + 8#64) stop) (sp + 56#64) place) (vec + 8#64)
        (place + 24#64)) := by
    have slot : (sp + 56#64, 8) ∈ (place, 24) :: (vec + 8#64, 8) :: spots sp [(56#64, 8)] := by
      simp [spots]
    exact ((Changes.store List.mem_cons_self (off := 8) (by decide) rfl _ _).trans
      (.store slot (off := 0) (by decide) (by simp) _ _)).trans
      (.store (List.mem_cons_of_mem _ List.mem_cons_self) (off := 0) (by decide) (by simp) _ _)
  have wide : ∀ q ∈ (place, 24) :: (vec + 8#64, 8) :: spots sp [(56#64, 8)],
      UserSpan p.writable q.1 q.2 := List.forall_mem_cons.mpr ⟨write, List.forall_mem_cons.mpr
    ⟨v8, List.forall_mem_singleton.mpr (room.store 56#64 8 (by decide))⟩⟩
  have now := full.changes built wide
  have p8 := low.field 8 8 (by decide)
  have h8 : DisjointRead (vec + 8#64) 8 (place + 8#64) 8 :=
    (gap'.storeField 8 8 (by decide)).field 8 8 (by decide)
  have p0 : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 place 8 := by
    simpa using low.field 0 8 (by decide)
  have p16 := low.field 16 8 (by decide)
  have h0 : DisjointRead (vec + 8#64) 8 place 8 := by
    simpa using (gap'.storeField 8 8 (by decide)).field 0 8 (by decide)
  have h16 : DisjointRead (vec + 8#64) 8 (place + 16#64) 8 :=
    (gap'.storeField 8 8 (by decide)).field 16 8 (by decide)
  x86_steps 1 linked ex room [top]
  refine enterPiece .dup 235 now (by decide) fun code exT => ?_
  simp only [Piece.image] at code exT
  have farVec : DisjointRead (vec + 8#64) 8 (sp - BitVec.ofNat 64 65760) 67616 :=
    (show DisjointRead vec 24 (sp - BitVec.ofNat 64 65760) 67616 from
      awayVec.symm.reads).storeField 8 8 (by decide)
  x86_steps 1 code exT room [top, frame, from_, hold, StackReads.beyond far,
    StackReads.beyondTop farVec, Counts.span, Counts.distance]
  refine ⟨by dsimp only; decide, _, .refl, _, built, ?_, ?_, ?_, ?_, ⟨?_, rfl,
    by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl,
    by simp [calleeSaved, put_apply]⟩, rfl, rfl⟩
  · x86_norm [StackReads.foreign p0, h0.read_store]
  · x86_norm [StackReads.foreign p8, h8.read_store]
  · x86_norm [StackReads.foreign p16, h16.read_store]
  · x86_norm [at_]
  · dsimp only [HeapService.base]; decide

/-- The loop goes on after the release. -/
theorem dupDone (linked : Linked p m) :
    CheckedArrives p ⟨evalEntry + 6909, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 638 ∧ t.fsBase = fs ∧ t.regs = r ∧ t.mem = m) := by
  have ex := (linked.piece .dup).2
  replace linked := (linked.piece .dup).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 6909 = Piece.dup.base + 253 by decide]
  x86_block linked
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Interpreter
