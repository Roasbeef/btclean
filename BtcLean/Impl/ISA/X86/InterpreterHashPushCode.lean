import BtcLean.Impl.ISA.X86.InterpreterDupPushCode

/-!
  # The result of HASH160 on x86-64

  The handler removes the top element and puts a copy of the result in its
  place. The stack has room for it, because an element was just removed.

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
  {f : Flags} {n c count : Nat}

/-- The end of the stack moves back by one header. An element with a block
releases it. -/
theorem hashPop (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (read : UserSpan p.readable vec 24) (writeVec : UserSpan p.writable vec 24)
    (first : readLE m vec 8 = out) (last : readLE m (vec + 8#64) 8 = place + 24#64)
    (at_ : place = out + word (24 * count)) (small : count ≤ 2047)
    (source : UserSpan p.readable place 24) (apart : Apart (vec, 24) (place, 24))
    (begin_ : readLE m place 8 = a) (stop_ : readLE m (place + 16#64) 8 = a + word c) :
    CheckedArrives p ⟨evalEntry + 9658, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes [(vec + 8#64, 8)] m heap ∧ readLE heap (vec + 8#64) 8 = place ∧
      if a = 0 then t.pc = evalEntry + 2903 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧
        (∀ j ∈ calleeSaved, t.regs j = put (put r 14 vec) 3 place j) ∧ t.mem = heap
      else Calling sp fs (put (put r 14 vec) 3 place) heap (HeapService.delete).base
        (evalEntry + 2899) t ∧ t.regs 7 = a ∧ t.regs 6 = word c) := by
  have full := linked
  have ex := (linked.piece .digest).2
  replace linked := (linked.piece .digest).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 9658 = Piece.digest.base + 135 by decide]
  x86_steps 1 linked ex room [top]
  refine enterPiece .hash 279 full (by decide) fun code exT => ?_
  simp only [Piece.image] at code exT
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have w8 : UserSpan p.writable (vec + 8#64) 8 := writeVec.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have s16 : UserSpan p.readable (place + 16#64) 8 := source.field 16 8 (by decide)
  have s0 : UserSpan p.readable place 8 := by simpa using source.field 0 8 (by decide)
  obtain ⟨some, long, -⟩ := end_differs at_ small
  have gap : DisjointRead (vec + 8#64) 8 (place + 16#64) 8 :=
    ((show DisjointRead vec 24 place 24 from apart.reads).storeField 8 8 (by decide)).field 16 8
      (by decide)
  x86_steps 2 code exT room [top, frame, vecAt, first, last, some, begin_, stop_, gap.read_store,
    Bool.false_eq_true, ↓reduceIte, Counts.span, Counts.distance]
  have built : Changes [(vec + 8#64, 8)] m (storeLE 8 m (vec + 8#64) place) := storeLE_changes
  have now := full.changes built (List.forall_mem_singleton.mpr w8)
  refine enterPiece .hash 318 now (by decide) fun code exT => ?_
  simp only [Piece.image] at code exT
  by_cases none : a = 0
  · subst none
    x86_steps 1 code exT room [beq_self_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, _, built, StackReads.eight _ _ _, by dsimp only; decide,
      rfl, top, by simp [calleeSaved, put_apply], rfl⟩
  · have some' : (a == 0#64) = false := by simpa using none
    x86_steps 2 code exT room [top, some', gap.read_store, stop_, Bool.false_eq_true, ↓reduceIte,
      Counts.span, Counts.distance]
    refine ⟨by dsimp only; decide, _, .refl, _, built, StackReads.eight _ _ _, ?_⟩
    rw [ite_eq_right (show ¬a = 0#64 from none)]
    exact ⟨⟨by dsimp only [HeapService.base]; decide, rfl, by rw [linkSlot_eq]; rfl,
      by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl, rfl⟩

/-- The top header is read again after the release. -/
theorem hashPopped (linked : Linked p m) (at_ : r 14 = vec) (read : UserSpan p.readable vec 24)
    (last : readLE m (vec + 8#64) 8 = place) :
    CheckedArrives p ⟨evalEntry + 2899, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 2903 ∧ t.fsBase = fs ∧ (∀ j, j ≠ 3 → t.regs j = r j) ∧
      t.regs 3 = place ∧ t.mem = m) := by
  have ex := (linked.piece .hash).2
  replace linked := (linked.piece .hash).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 2899 = Piece.hash.base + 335 by decide]
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  x86_steps 1 linked ex linked [at_, last] 339
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl,
    fun j ne => by simp [put_apply, ne], rfl, rfl⟩

/-- The result needs a block of its own. -/
theorem hashRoom (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (at_ : r 3 = place)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (cap : readLE m (vec + 16#64) 8 = stop) (some : place ≠ stop)
    (first : readLE m (sp + 960#64) 8 = b) (last : readLE m (sp + 968#64) 8 = b + 20#64)
    (write : UserSpan p.writable place 24) :
    CheckedArrives p ⟨evalEntry + 2903, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes [(place, 24)] m heap ∧
      Calling sp fs (put r 13 20#64) heap (HeapService.new).base (evalEntry + 2969) t ∧
      t.regs 7 = word 20) := by
  have ex := (linked.piece .hash).2
  replace linked := (linked.piece .hash).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 2903 = Piece.hash.base + 339 by decide]
  have r16 : UserSpan p.readable (vec + 16#64) 8 := read.field 16 8 (by decide)
  have w16 : UserSpan p.writable (place + 16#64) 8 := write.field 16 8 (by decide)
  have w0 : UserSpan p.writable place 16 := by simpa using write.field 0 16 (by decide)
  have differ : (place == stop) = false := by simpa using some
  have size : b + (20#64 + -b) = 20#64 := by bv_omega
  have long : (b + 20#64 == b) = false := by simp
  have plus : decide ((20#64 : Word).toInt < 0) = false := by decide
  x86_steps 6 linked ex room [top, frame, at_, vecAt, cap, differ, first, last, size, long, plus,
    Bool.false_eq_true, ↓reduceIte]
  have built : Changes [(place, 24)] m (storeLE 8 (storeLE 8 (storeLE 8 m (place + 16#64)
      0#64) place 0#64) (place + 8#64) 0#64) := by field_changes
  refine ⟨by dsimp only; decide, _, .refl, _, built,
    ⟨by dsimp only [HeapService.base]; decide, rfl, by rw [linkSlot_eq]; rfl,
      by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl⟩

/-- The new block goes into the header, and the copy starts. -/
theorem hashStore (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (at_ : r 3 = place) (size : r 13 = 20#64)
    (block : r 0 = a) (write : UserSpan p.writable place 24)
    (away : DisjointRead place 24 (sp - BitVec.ofNat 64 65760) 67616)
    (first : readLE m (sp + 960#64) 8 = b) (last : readLE m (sp + 968#64) 8 = b + 20#64) :
    CheckedArrives p ⟨evalEntry + 2969, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes [(place, 24)] m heap ∧ readLE heap place 8 = a ∧
      readLE heap (place + 16#64) 8 = a + word 20 ∧
      Calling sp fs (put (put r 13 b) 14 20#64) heap (HeapService.move).base (evalEntry + 3032) t ∧
        t.regs 7 = a ∧ t.regs 6 = b ∧ t.regs 2 = word 20) := by
  have ex := (linked.piece .hash).2
  replace linked := (linked.piece .hash).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 2969 = Piece.hash.base + 405 by decide]
  have w16 : UserSpan p.writable (place + 16#64) 8 := write.field 16 8 (by decide)
  have w0 : UserSpan p.writable place 16 := by simpa using write.field 0 16 (by decide)
  have span : b + (20#64 + -b) = 20#64 := by bv_omega
  have big : decide ((20#64 : Word).toInt ≤ (1#64 : Word).toInt) = false := by decide
  x86_steps 4 linked ex room [top, frame, at_, size, block, first, last, span, big,
    Bool.false_eq_true, ↓reduceIte,
    StackReads.beyond away, StackReads.beyondTop away]
  have built : Changes [(place, 24)] m (storeLE 8 (storeLE 8 (storeLE 8 m (place + 16#64)
      (20#64 + a)) place a) (place + 8#64) a) := by field_changes
  refine ⟨by dsimp only; decide, _, .refl, _, built, ?_, ?_, ⟨?_, rfl,
    by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl,
    by simp [calleeSaved, put_apply]⟩, rfl, rfl, rfl⟩
  · x86_norm [at_]
  · x86_norm [at_]
    exact BitVec.add_comm _ _
  · dsimp only [HeapService.base]; decide

/-- The end of the element and the end of the stack are stored. The result
is released. -/
theorem hashPublish (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (at_ : r 3 = place)
    (block : r 0 = a) (from_ : r 13 = b) (size : r 14 = 20#64)
    (vecAt : readLE m (sp + 160#64) 8 = vec)
    (read : UserSpan p.readable vec 24) (writeVec : UserSpan p.writable vec 24)
    (last : readLE m (vec + 8#64) 8 = place) (write : UserSpan p.writable place 24)
    (away : Apart (place, 24) (sp - BitVec.ofNat 64 65760, 67616))
    (awayVec : Apart (sp - BitVec.ofNat 64 65760, 67616) (vec, 24))
    (apart : Apart (place, 24) (vec, 24)) (hold : readLE m (sp + 976#64) 8 = b + 20#64) :
    CheckedArrives p ⟨evalEntry + 3032, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes ((place, 24) :: (vec + 8#64, 8) :: spots sp [(56#64, 8)]) m heap ∧
      readLE heap place 8 = readLE m place 8 ∧ readLE heap (place + 8#64) 8 = a + word 20 ∧
      readLE heap (place + 16#64) 8 = readLE m (place + 16#64) 8 ∧
      readLE heap (vec + 8#64) 8 = place + 24#64 ∧
      Calling sp fs r heap (HeapService.delete).base (evalEntry + 3093) t ∧
      t.regs 7 = b ∧ t.regs 6 = word 20) := by
  have far : DisjointRead place 24 (sp - BitVec.ofNat 64 65760) 67616 := away.reads
  have low : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 place 24 := away.symm.reads
  have lowVec : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 vec 24 := awayVec.reads
  have gap : DisjointRead place 24 vec 24 := apart.reads
  have gap' : DisjointRead vec 24 place 24 := apart.symm.reads
  have ex := (linked.piece .hash).2
  replace linked := (linked.piece .hash).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 3032 = Piece.hash.base + 468 by decide]
  have w8 : UserSpan p.writable (place + 8#64) 8 := write.field 8 8 (by decide)
  have v8 : UserSpan p.writable (vec + 8#64) 8 := writeVec.field 8 8 (by decide)
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have g8 : DisjointRead (place + 8#64) 8 (vec + 8#64) 8 :=
    (gap.storeField 8 8 (by decide)).field 8 8 (by decide)
  have s8 := lowVec.field 8 8 (by decide)
  have p8 := low.field 8 8 (by decide)
  have p16 := low.field 16 8 (by decide)
  have p0 : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 place 8 := by
    simpa using low.field 0 8 (by decide)
  have h8 : DisjointRead (vec + 8#64) 8 (place + 8#64) 8 :=
    (gap'.storeField 8 8 (by decide)).field 8 8 (by decide)
  have h0 : DisjointRead (vec + 8#64) 8 place 8 := by
    simpa using (gap'.storeField 8 8 (by decide)).field 0 8 (by decide)
  have h16 : DisjointRead (vec + 8#64) 8 (place + 16#64) 8 :=
    (gap'.storeField 8 8 (by decide)).field 16 8 (by decide)
  have span : b + (20#64 + -b) = 20#64 := by bv_omega
  have farVec : DisjointRead (vec + 8#64) 8 (sp - BitVec.ofNat 64 65760) 67616 :=
    (show DisjointRead vec 24 (sp - BitVec.ofNat 64 65760) 67616 from
      awayVec.symm.reads).storeField 8 8 (by decide)
  x86_steps 4 linked ex room [top, frame, at_, block, from_, size, hold, vecAt, last, span,
    StackReads.beyond far, StackReads.beyondTop far, g8.read_store, StackReads.foreign s8,
    StackReads.beyondTop farVec]
  refine ⟨by dsimp only; decide, _, .refl, _, ?_, ?_, ?_, ?_, ?_, ⟨?_, rfl,
    by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl,
    by simp [calleeSaved, put_apply]⟩, rfl, rfl⟩
  · have slot : (sp + 56#64, 8) ∈ (place, 24) :: (vec + 8#64, 8) :: spots sp [(56#64, 8)] := by
      simp [spots]
    exact ((Changes.store List.mem_cons_self (off := 8) (by decide) rfl _ _).trans
      (.store slot (off := 0) (by decide) (by simp) _ _)).trans
      (.store (List.mem_cons_of_mem _ List.mem_cons_self) (off := 0) (by decide) (by simp) _ _)
  · x86_norm [StackReads.foreign p0, h0.read_store]
  · x86_norm [StackReads.foreign p8, h8.read_store]
  · x86_norm [StackReads.foreign p16, h16.read_store]
  · x86_norm [at_]
  · dsimp only [HeapService.base]; decide

/-- The loop goes on after the release. -/
theorem hashDone (linked : Linked p m) :
    CheckedArrives p ⟨evalEntry + 3093, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 638 ∧ t.fsBase = fs ∧ t.regs = r ∧ t.mem = m) := by
  have ex := (linked.piece .hash).2
  replace linked := (linked.piece .hash).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 3093 = Piece.hash.base + 529 by decide]
  x86_block linked
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Interpreter
