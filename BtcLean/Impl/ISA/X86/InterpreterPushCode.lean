import BtcLean.Impl.ISA.X86.InterpreterClassify

/-!
  # The code of the push opcodes on x86-64

  The handler clears the next header, requests a block for a nonempty
  payload and copies the payload there. An empty payload gets no block.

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

variable {p : Permissions} {m : Memory} {fs sp vec place stop a b altHi altLo : Word}
  {r : Nat → Word} {f : Flags} {n : Nat}

/-- The callee-saved registers during the push handler. -/
def pushing (place x : Word) (r : Nat → Word) : Nat → Word := put (put r 3 place) 13 x

/-- Stores to the fields of one object change only that object. -/
macro (name := fieldChanges) "field_changes" : tactic => `(tactic| (
  repeat first
    | with_reducible exact Changes.refl
    | with_reducible refine StackReads.field ?_ _ (by decide)
    | with_reducible refine StackReads.fieldTop ?_ (by decide)))

/-- There is room for one more header. -/
theorem pushEnter (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (last : readLE m (vec + 8#64) 8 = place) (cap : readLE m (vec + 16#64) 8 = stop)
    (some : place ≠ stop) (write : UserSpan p.writable place 24)
    (away : DisjointRead place 24 (sp - BitVec.ofNat 64 65760) 67616)
    (begin_ : readLE m (sp + 288#64) 8 = a) (end_ : readLE m (sp + 296#64) 8 = a + word n)
    (short : n ≤ 520) :
    CheckedArrives p ⟨evalEntry + 1754, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes [(place, 24)] m heap ∧
      if n = 0 then t.pc = evalEntry + 1887 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧
        (∀ j ∈ calleeSaved, t.regs j = pushing place 0 r j) ∧ t.regs 1 = 0 ∧ t.mem = heap ∧
        readLE t.mem place 8 = 0 ∧ readLE t.mem (place + 16#64) 8 = 0
      else Calling sp fs (pushing place (word n) r) heap (HeapService.new).base
          (evalEntry + 1824) t ∧
        t.regs 7 = word n) := by
  have full := linked
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 1754 = Piece.loop.base + 1264 by decide]
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r16 : UserSpan p.readable (vec + 16#64) 8 := read.field 16 8 (by decide)
  have w16 : UserSpan p.writable (place + 16#64) 8 := write.field 16 8 (by decide)
  have w0 : UserSpan p.writable place 16 := by simpa using write.field 0 16 (by decide)
  have differ : (place == stop) = false := by simpa using some
  x86_steps 3 linked ex room [top, frame, vecAt, last, cap, differ, begin_, end_, Counts.span,
    Counts.distance, Bool.false_eq_true, ↓reduceIte, StackReads.beyond away,
    StackReads.beyondTop away] 1397
  by_cases none : n = 0
  · subst none
    rw [show (word 0) = 0#64 from rfl, BitVec.add_zero] at *
    have same : a + -a = 0#64 := BitVec.add_right_neg a
    have few : decide ((0#64 : Word).toInt ≤ (1#64 : Word).toInt) = true := by decide
    x86_steps 5 linked ex room [top, frame, beq_self_eq_true, begin_, end_, same, few,
      ↓reduceIte, StackReads.beyond away, StackReads.beyondTop away] 1397
    have built : Changes [(place, 24)] m
        (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (place + 16#64) 0#64)
          place 0#64) (place + 8#64) 0#64) (place + 16#64) (BitVec.zeroExtend 64
          (BitVec.truncate 32 0#64))) place (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)))
          (place + 8#64) (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64))) := by
      field_changes
    have tail := (full.changes built (List.forall_mem_singleton.mpr write)).piece .tail
    simp only [Piece.image] at tail
    obtain ⟨code, exT⟩ := tail
    rw [show Piece.loop.base + 7681#64 = Piece.tail.base + 155#64 by decide]
    x86_steps 1 code exT room [top]
    refine ⟨by dsimp only; decide, _, .refl, _, built, by dsimp only; decide, rfl, top, ?_, rfl,
      rfl, ?_, ?_⟩
    · simp [calleeSaved, put_apply, pushing]
    · x86_norm [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 by decide]
    · x86_norm [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 by decide]
  · have plus : decide ((word n).toInt < 0) = false := by
      rw [BitVec.toInt_eq_toNat_of_lt (by rw [Counts.value (by omega)]; omega)]
      exact decide_eq_false (by omega)
    x86_steps 3 linked ex room [top, frame, Counts.differ a (n := n) (by omega) (by omega), plus,
      Counts.span, Counts.distance, Bool.false_eq_true, ↓reduceIte] 1397
    simp only [none, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, _, ?_, ⟨by dsimp only [HeapService.base]; decide, rfl,
      by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl,
      by simp [calleeSaved, put_apply, pushing]⟩, rfl⟩
    field_changes

/-- The new block goes into the header, and the copy starts. A single byte is
copied without a call. -/
theorem pushStore (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (at_ : r 3 = place) (size : r 13 = word n)
    (block : r 0 = b) (write : UserSpan p.writable place 24)
    (away : DisjointRead place 24 (sp - BitVec.ofNat 64 65760) 67616)
    (begin_ : readLE m (sp + 288#64) 8 = a) (end_ : readLE m (sp + 296#64) 8 = a + word n)
    (pos : 0 < n) (short : n ≤ 520) (from_ : UserSpan p.readable a 1)
    (into : UserSpan p.writable b 1) :
    CheckedArrives p ⟨evalEntry + 1824, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes [(place, 24)] m heap ∧ readLE heap place 8 = b ∧
      readLE heap (place + 16#64) 8 = b + word n ∧
      if n = 1 then t.pc = evalEntry + 1887 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧
        (∀ j ∈ calleeSaved, t.regs j = pushing place (word n) r j) ∧ t.regs 1 = b ∧
        t.mem = storeLE 1 heap b (readLE heap a 1)
      else Calling sp fs (pushing place (word n) r) heap (HeapService.move).base
          (evalEntry + 1884) t ∧
        t.regs 7 = b ∧ t.regs 6 = a ∧ t.regs 2 = word n) := by
  have full := linked
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 1824 = Piece.loop.base + 1334 by decide]
  have w16 : UserSpan p.writable (place + 16#64) 8 := write.field 16 8 (by decide)
  have w0 : UserSpan p.writable place 16 := by simpa using write.field 0 16 (by decide)
  have value := Counts.value (n := n) (by omega)
  have cond : decide ((word n).toInt ≤ (1#64 : Word).toInt) = decide (n = 1) := by
    rw [BitVec.toInt_eq_toNat_of_lt (by omega), value]
    have : (1#64 : Word).toInt = 1 := by decide
    exact decide_eq_decide.mpr (by omega)
  x86_steps 3 linked ex room [top, frame, at_, size, block, begin_, end_, Counts.span,
    Counts.distance, cond, StackReads.beyond away, StackReads.beyondTop away] 1397
  have built : Changes [(place, 24)] m (storeLE 8 (storeLE 8 (storeLE 8 m (place + 16#64)
      (word n + b)) place b) (place + 8#64) b) := by
    field_changes
  by_cases single : n = 1
  · subst single
    simp only [decide_true, ↓reduceIte]
    have tail := (full.changes built (List.forall_mem_singleton.mpr write)).piece .tail
    simp only [Piece.image] at tail
    obtain ⟨code, exT⟩ := tail
    rw [show Piece.loop.base + 7681#64 = Piece.tail.base + 155#64 by decide]
    x86_steps 3 code exT room [top, word, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, _, built, ?_, ?_, by dsimp only; decide, rfl, top,
      ?_, rfl, rfl⟩
    · x86_norm [at_]
    · x86_norm [word, BitVec.add_comm 1#64 b]
    · simp [calleeSaved, put_apply, pushing, at_]
  · simp only [single, decide_false, Bool.false_eq_true, ↓reduceIte]
    x86_walk linked ex room [top]
    refine ⟨by dsimp only; decide, _, .refl, _, built, ?_, ?_, ⟨?_, rfl,
      by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl,
      by simp [calleeSaved, put_apply, pushing, at_]⟩, rfl, rfl, rfl⟩
    · x86_norm [at_]
    · x86_norm [BitVec.add_comm (word n) b]
    · dsimp only [HeapService.base]; decide

/-- memmove returns the start of the copy. -/
theorem pushCopied (linked : Linked p m) :
    CheckedArrives p ⟨evalEntry + 1884, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 1887 ∧ t.fsBase = fs ∧ t.regs 1 = r 0 ∧
      (∀ j, j ≠ 1 → t.regs j = r j) ∧ t.mem = m) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 1884 = Piece.loop.base + 1394 by decide]
  x86_block linked 1397
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl,
    fun j ne => by simp [put_apply, ne], rfl⟩

/-- The end of the element and the end of the stack are stored. The new
number of elements goes to the size check. -/
theorem pushPublish {count : Nat} (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (at_ : r 3 = place) (size : r 13 = word n)
    (block : r 1 = b) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (read : UserSpan p.readable vec 24) (writeVec : UserSpan p.writable vec 24)
    (last : readLE m (vec + 8#64) 8 = place) (first : readLE m vec 8 = stop)
    (rows : place = stop + word (24 * count)) (small : count ≤ 8000511)
    (write : UserSpan p.writable place 24)
    (away : Apart (place, 24) (sp - BitVec.ofNat 64 65760, 67616))
    (awayVec : Apart (sp - BitVec.ofNat 64 65760, 67616) (vec, 24))
    (apart : Apart (place, 24) (vec, 24))
    (alt : readLE m (sp + 320#64) 8 = altLo) (altEnd : readLE m (sp + 328#64) 8 = altHi) :
    CheckedArrives p ⟨evalEntry + 1887, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 684 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = r 5 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = altHi ∧ t.regs 15 = altLo ∧ t.regs 2 = word (count + 1) ∧
      Changes ((place, 24) :: (vec + 8#64, 8) :: spots sp [(112#64, 8)]) m t.mem ∧
      readLE t.mem place 8 = readLE m place 8 ∧
      readLE t.mem (place + 8#64) 8 = b + word n ∧
      readLE t.mem (place + 16#64) 8 = readLE m (place + 16#64) 8 ∧
      readLE t.mem (vec + 8#64) 8 = place + 24#64 ∧
      readLE t.mem (sp + 112#64) 4 = 4294967295#64) := by
  have far : DisjointRead place 24 (sp - BitVec.ofNat 64 65760) 67616 := away.reads
  have low : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 place 24 := away.symm.reads
  have lowVec : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 vec 24 := awayVec.reads
  have gap : DisjointRead place 24 vec 24 := apart.reads
  have gap' : DisjointRead vec 24 place 24 := apart.symm.reads
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 1887 = Piece.loop.base + 1397 by decide]
  have w8 : UserSpan p.writable (place + 8#64) 8 := write.field 8 8 (by decide)
  have v8 : UserSpan p.writable (vec + 8#64) 8 := writeVec.field 8 8 (by decide)
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have g8 : DisjointRead (place + 8#64) 8 (vec + 8#64) 8 :=
    (gap.storeField 8 8 (by decide)).field 8 8 (by decide)
  have g0 : DisjointRead (place + 8#64) 8 vec 8 := by
    simpa using (gap.storeField 8 8 (by decide)).field 0 8 (by decide)
  have s8 := lowVec.field 8 8 (by decide)
  have s0 : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 vec 8 := by
    simpa using lowVec.field 0 8 (by decide)
  x86_steps 5 linked ex room [top, frame, at_, size, block, vecAt, last, first, alt, altEnd,
    StackReads.beyond far, StackReads.beyondTop far, g8.read_store, g0.read_store,
    StackReads.foreign s8, StackReads.foreign s0] 194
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
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl,
    rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := RV64.Eval.count stop (n := count + 1) (by omega)
    refine Eq.trans ?_ this
    change (place + (24#64 + -stop)).sshiftRight 3 * _ = _
    rw [rows, show BitVec.ofNat 64 (24 * (count + 1)) = word (24 * count) + 24#64 from
      (Counts.add (24 * count) 24).symm]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  · have slot : (sp + 112#64, 8) ∈ (place, 24) :: (vec + 8#64, 8) :: spots sp [(112#64, 8)] := by
      simp [spots]
    exact (((Changes.store List.mem_cons_self (off := 8) (by decide) rfl _ _).trans
      (.store slot (off := 0) (by decide) (by simp) _ _)).trans
      (.store (List.mem_cons_of_mem _ List.mem_cons_self) (off := 0) (by decide) (by simp)
        _ _)).trans (.store slot (off := 0) (by decide) (by simp) _ _)
  · x86_norm [StackReads.foreign p0, h0.read_store]
  · x86_norm [StackReads.foreign p8, h8.read_store]
  · x86_norm [StackReads.foreign p16, h16.read_store]
  · x86_norm [StackReads.foreign s8]
  · x86_norm [at_]
    decide

end BtcLean.Impl.ISA.X86.Interpreter
