import BtcLean.Impl.ISA.X86.InterpreterClassify
import BtcLean.Impl.ISA.X86.InterpreterDupPushCode

/-!
  # The answer of EQUAL on x86-64

  Core keeps two static vectors: an empty one for false and one with a
  single byte for true. The handler pushes a copy of one of them.

  Checked claims:
  * The machine steps before and after the request for the block.
  * EQUALVERIFY removes a true answer and fails on a false one.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp vec out place stop a b altHi altLo : Word}
  {r : Nat → Word} {f : Flags} {bit : Bool}

/-- The static vector for an answer. -/
def answerAt (bit : Bool) : Word := evalEntry + (if bit then 8022160#64 else 8022192#64)

/-- The length of the answer. -/
def answerSize (bit : Bool) : Nat := if bit then 1 else 0

/-- The static vector is selected. A true answer needs a block. -/
theorem equalPush (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (at_ : r 3 = place)
    (answer : (r 13).truncate 8 = if bit then 1#8 else 0#8)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (writeVec : UserSpan p.writable vec 24) (last : readLE m (vec + 8#64) 8 = place)
    (cap : readLE m (vec + 16#64) 8 = stop) (some : place ≠ stop)
    (write : UserSpan p.writable place 24)
    (away : Apart (place, 24) (sp - BitVec.ofNat 64 65760, 67616))
    (apart : Apart (place, 24) (vec, 24))
    (source : UserSpan p.readable (answerAt bit) 24)
    (awaySource : Apart (place, 24) (answerAt bit, 24))
    (begin_ : readLE m (answerAt bit) 8 = a)
    (end_ : readLE m (answerAt bit + 8#64) 8 = a + word (answerSize bit)) :
    CheckedArrives p ⟨evalEntry + 17872, r, f, m, fs⟩ (fun t =>
      if bit then ∃ heap, Changes [(place, 24)] m heap ∧
        Calling sp fs (put (put r 14 (answerAt true)) 15 1) heap (HeapService.new).base
          (evalEntry + 17952) t ∧ t.regs 7 = word 1
      else t.pc = evalEntry + 18027 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = r 5 ∧
        t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧ Changes [(place, 24), (vec + 8#64, 8)] m t.mem ∧
        readLE t.mem place 8 = 0 ∧ readLE t.mem (place + 8#64) 8 = 0 ∧
        readLE t.mem (place + 16#64) 8 = 0 ∧ readLE t.mem (vec + 8#64) 8 = place + 24#64) := by
  have full := linked
  have ex := (linked.piece .compare).2
  replace linked := (linked.piece .compare).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 17872 = Piece.compare.base + 143 by decide]
  have r16 : UserSpan p.readable (vec + 16#64) 8 := read.field 16 8 (by decide)
  have w16 : UserSpan p.writable (place + 16#64) 8 := write.field 16 8 (by decide)
  have w0 : UserSpan p.writable place 16 := by simpa using write.field 0 16 (by decide)
  have s8 : UserSpan p.readable (answerAt bit + 8#64) 8 := source.field 8 8 (by decide)
  have s0 : UserSpan p.readable (answerAt bit) 8 := by simpa using source.field 0 8 (by decide)
  have differ : (stop == place) = false := by simpa using fun eq => some eq.symm
  have test : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64
      (BitVec.truncate 8 (r 13)))) == 0#64) = !bit := by
    rw [answer]
    cases bit <;> decide
  have there (i : Nat) (fit : i + 8 ≤ 24) (o : Word) (n : Nat) (fit' : o.toNat + n ≤ 24) (v : Word)
      (h : Memory) : readLE (storeLE n h (place + o) v) (answerAt bit + BitVec.ofNat 64 i) 8 =
        readLE h (answerAt bit + BitVec.ofNat 64 i) 8 := by
    have gap := (awaySource.reads.storeField o.toNat n fit').field i 8 fit
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at gap
    exact gap.read_store _ _
  have zero (h : Memory) (v : Word) (n : Nat) (fit : n ≤ 24) :
      readLE (storeLE n h place v) (answerAt bit) 8 = readLE h (answerAt bit) 8 := by
    simpa using there 0 (by decide) 0#64 n (by simpa using fit) v h
  have zero8 (h : Memory) (v : Word) (n : Nat) (fit : n ≤ 24) :
      readLE (storeLE n h place v) (answerAt bit + 8#64) 8 = readLE h (answerAt bit + 8#64) 8 := by
    simpa using there 8 (by decide) 0#64 n (by simpa using fit) v h
  have at8 (h : Memory) (v : Word) := there 0 (by decide) 8#64 8 (by decide) v h
  have at16 (h : Memory) (v : Word) := there 0 (by decide) 16#64 8 (by decide) v h
  have both8 (h : Memory) (v : Word) := there 8 (by decide) 8#64 8 (by decide) v h
  have both16 (h : Memory) (v : Word) := there 8 (by decide) 16#64 8 (by decide) v h
  simp only [BitVec.add_zero] at at8 at16
  cases bit
  · have at_false : Piece.compare.base + 8004463#64 = answerAt false := by decide
    rw [show word (answerSize false) = 0#64 from rfl, BitVec.add_zero] at end_
    x86_block linked 164
    x86_norm [test, at_false, Bool.not_false, ↓reduceIte]
    have w8 : UserSpan p.writable (place + 8#64) 8 := write.field 8 8 (by decide)
    have far : DisjointRead place 24 (sp - BitVec.ofNat 64 65760) 67616 := away.reads
    have few : decide ((0#64 : Word).toInt ≤ (1#64 : Word).toInt) = true := by decide
    have none : ((0#64 : Word) == 1#64) = false := by decide
    have low : BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 := by decide
    x86_steps 10 linked ex room [top, frame, at_, vecAt, cap, differ, zero, zero8, at8, at16, both8,
      both16, begin_, end_, beq_self_eq_true, BitVec.add_right_neg, few, none, low, Bool.not_false,
      StackReads.beyond far, StackReads.beyondTop far, Bool.false_eq_true, ↓reduceIte]
    have now := full.changes blank_changes (List.forall_mem_singleton.mpr write)
    have kept := (blank_changes.read (Clear.apart (r := (vec + 8#64, 8))
      (List.forall_mem_singleton.mpr (apart.mono_right (vecField vec))))).trans last
    refine enterPiece (m := blank m place) .compare 293 now (by decide) fun code exT => ?_
    simp only [Piece.image] at code exT
    have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
    have v8 : UserSpan p.writable (vec + 8#64) 8 := writeVec.field 8 8 (by decide)
    x86_steps 1 code exT room [top, kept] 298
    exact ⟨⟨r8, v8⟩, by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl,
      rfl, blank_pushed apart⟩
  · have at_true : Piece.compare.base + 8004431#64 = answerAt true := by decide
    rw [show word (answerSize true) = 1#64 from rfl] at end_
    have long : (a + 1#64 == a) = false := by simp
    have size : a + (1#64 + -a) = 1#64 := by bv_omega
    have plus : decide ((1#64 : Word).toInt < 0) = false := by decide
    x86_block linked 164
    x86_norm [test, at_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    x86_steps 6 linked ex room [top, frame, at_, vecAt, cap, differ, zero, zero8, at16, both16,
      begin_, end_, long, size, plus, Bool.false_eq_true, ↓reduceIte]
    have built : Changes [(place, 24)] m (storeLE 8 (storeLE 8 (storeLE 8 m (place + 16#64) 0#64)
        place 0#64) (place + 8#64) 0#64) := by field_changes
    exact ⟨by dsimp only; decide, _, .refl, _, built, ⟨by dsimp only [HeapService.base]; decide,
      rfl, by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl,
      by simp [calleeSaved, put_apply]⟩, rfl⟩

/-- The new block goes into the header and gets the single byte. -/
theorem equalStore (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (at_ : r 3 = place)
    (source_ : r 14 = answerAt true) (size : r 15 = 1) (block : r 0 = b)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (writeVec : UserSpan p.writable vec 24) (last : readLE m (vec + 8#64) 8 = place)
    (write : UserSpan p.writable place 24)
    (away : Apart (place, 24) (sp - BitVec.ofNat 64 65760, 67616))
    (apart : Apart (place, 24) (vec, 24)) (into : UserSpan p.writable b 1)
    (source : UserSpan p.readable (answerAt true) 24)
    (awaySource : Apart (place, 24) (answerAt true, 24))
    (begin_ : readLE m (answerAt true) 8 = a)
    (end_ : readLE m (answerAt true + 8#64) 8 = a + 1#64)
    (from_ : UserSpan p.readable a 1) (awayBlock : Apart (b, 1) (vec, 24))
    (awayFrame : Apart (b, 1) (sp - BitVec.ofNat 64 65760, 67616)) :
    CheckedArrives p ⟨evalEntry + 17952, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes [(place, 24)] m heap ∧ readLE heap place 8 = b ∧
      readLE heap (place + 16#64) 8 = b + 1#64 ∧
      Changes [(place + 8#64, 8), (vec + 8#64, 8)] (storeLE 1 heap b (readLE heap a 1)) t.mem ∧
      t.pc = evalEntry + 18027 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = r 5 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
      readLE t.mem (place + 8#64) 8 = b + 1#64 ∧ readLE t.mem (vec + 8#64) 8 = place + 24#64) := by
  have full := linked
  have ex := (linked.piece .compare).2
  replace linked := (linked.piece .compare).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 17952 = Piece.compare.base + 223 by decide]
  have w16 : UserSpan p.writable (place + 16#64) 8 := write.field 16 8 (by decide)
  have w0 : UserSpan p.writable place 16 := by simpa using write.field 0 16 (by decide)
  have s8 : UserSpan p.readable (answerAt true + 8#64) 8 := source.field 8 8 (by decide)
  have s0 : UserSpan p.readable (answerAt true) 8 := by simpa using source.field 0 8 (by decide)
  have there (i : Nat) (fit : i + 8 ≤ 24) (o : Word) (n : Nat) (fit' : o.toNat + n ≤ 24) (v : Word)
      (h : Memory) : readLE (storeLE n h (place + o) v) (answerAt true + BitVec.ofNat 64 i) 8 =
        readLE h (answerAt true + BitVec.ofNat 64 i) 8 := by
    have gap := (awaySource.reads.storeField o.toNat n fit').field i 8 fit
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at gap
    exact gap.read_store _ _
  have zero (h : Memory) (v : Word) (n : Nat) (fit : n ≤ 24) :
      readLE (storeLE n h place v) (answerAt true) 8 = readLE h (answerAt true) 8 := by
    simpa using there 0 (by decide) 0#64 n (by simpa using fit) v h
  have zero8 (h : Memory) (v : Word) (n : Nat) (fit : n ≤ 24) :
      readLE (storeLE n h place v) (answerAt true + 8#64) 8 =
        readLE h (answerAt true + 8#64) 8 := by
    simpa using there 8 (by decide) 0#64 n (by simpa using fit) v h
  have at8 (h : Memory) (v : Word) := there 0 (by decide) 8#64 8 (by decide) v h
  have at16 (h : Memory) (v : Word) := there 0 (by decide) 16#64 8 (by decide) v h
  have both8 (h : Memory) (v : Word) := there 8 (by decide) 8#64 8 (by decide) v h
  have both16 (h : Memory) (v : Word) := there 8 (by decide) 16#64 8 (by decide) v h
  simp only [BitVec.add_zero] at at8 at16
  have span : a + (1#64 + -a) = 1#64 := by bv_omega
  have few : decide ((1#64 : Word).toInt ≤ (1#64 : Word).toInt) = true := by decide
  x86_steps 6 linked ex room [top, frame, at_, source_, size, block, zero, zero8, at8, at16, both8,
    both16, begin_, end_, span, few, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte]
  have built : Changes [(place, 24)] m (storeLE 8 (storeLE 8 (storeLE 8 m (place + 16#64)
      (1#64 + b)) place b) (place + 8#64) b) := by field_changes
  have head0 : readLE (storeLE 8 (storeLE 8 (storeLE 8 m (place + 16#64) (1#64 + b)) place b)
      (place + 8#64) b) place 8 = b := by x86_norm [at_]
  have head16 : readLE (storeLE 8 (storeLE 8 (storeLE 8 m (place + 16#64) (1#64 + b)) place b)
      (place + 8#64) b) (place + 16#64) 8 = b + 1#64 := by
    x86_norm [at_]
    exact BitVec.add_comm _ _
  generalize storeLE 8 (storeLE 8 (storeLE 8 m (place + 16#64) (1#64 + b)) place b)
    (place + 8#64) b = h1 at *
  have both : Changes [(place, 24), (b, 1)] m (storeLE 1 h1 b (readLE h1 a 1)) :=
    (Changes.wider built).trans (.behind storeLE_changes)
  have now := full.changes both (List.forall_mem_cons.mpr
    ⟨write, List.forall_mem_singleton.mpr into⟩)
  have kept := (both.read (Clear.apart (r := (vec + 8#64, 8)) (List.forall_mem_cons.mpr
    ⟨apart.mono_right (vecField vec), List.forall_mem_singleton.mpr
      (awayBlock.mono_right (vecField vec))⟩))).trans last
  have slot : Part (sp + 160#64, 8) (sp - BitVec.ofNat 64 65760, 67616) := by
    have fit : ((160#64 : Word) + 65760#64).toNat + 8 ≤ 67616 := by decide
    have := Part.at_ (s := (sp - 65760#64, 67616)) (160#64 + 65760#64) 8 fit
    rwa [show sp - 65760#64 + (160#64 + 65760#64) = sp + 160#64 by bv_omega] at this
  have vec' := (both.read (Clear.apart (r := (sp + 160#64, 8)) (List.forall_mem_cons.mpr
    ⟨away.mono_right slot, List.forall_mem_singleton.mpr (awayFrame.mono_right slot)⟩))).trans vecAt
  generalize same : storeLE 1 h1 b (readLE h1 a 1) = h2 at *
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have v8 : UserSpan p.writable (vec + 8#64) 8 := writeVec.field 8 8 (by decide)
  have w8 : UserSpan p.writable (place + 8#64) 8 := write.field 8 8 (by decide)
  have gap : DisjointRead (place + 8#64) 8 (vec + 8#64) 8 :=
    ((show DisjointRead place 24 vec 24 from apart.reads).storeField 8 8 (by decide)).field 8 8
      (by decide)
  have gap' : DisjointRead (vec + 8#64) 8 (place + 8#64) 8 :=
    ((show DisjointRead vec 24 place 24 from apart.symm.reads).storeField 8 8 (by decide)).field 8 8
      (by decide)
  refine enterPiece .compare 279 now (by decide) fun code exT => ?_
  simp only [Piece.image] at code exT
  x86_steps 2 code exT room [top, frame, at_, vec', kept, gap.read_store] 298
  refine ⟨⟨r8, v8⟩, by dsimp only; decide, _, .refl, h1, built, head0, head16, ?_,
    by dsimp only; decide, rfl, top, frame, rfl, rfl, ?_, StackReads.eight _ _ _⟩
  · rw [same]
    exact (Changes.store List.mem_cons_self (off := 0) (by decide) (by simp) _ _).trans
      (.store (List.mem_cons_of_mem _ List.mem_cons_self) (off := 0) (by decide) (by simp) _ _)
  · exact (gap'.read_store _ _).trans (StackReads.eight _ _ _)

/-- A true answer to EQUALVERIFY is removed again by a call. EQUAL goes on. -/
theorem equalEnd {op : Nat} (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (named : op = 0x87 ∨ op = 0x88)
    (opcode : readLE m (sp + 180#64) 4 = word op) {err : Word}
    (answer : (r 13).truncate 8 = if bit then 1#8 else 0#8)
    (errAt : readLE m (sp + 152#64) 8 = err) (some : err ≠ 0) (write : UserSpan p.writable err 4)
    (first : readLE m (sp + 320#64) 8 = altLo) (last : readLE m (sp + 328#64) 8 = altHi) :
    CheckedArrives p ⟨evalEntry + 18027, r, f, m, fs⟩ (fun t =>
      if op = 0x87 then t.pc = evalEntry + 638 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = r 5 ∧
        t.regs 12 = r 12 ∧ t.mem = m
      else if bit then t.pc = evalEntry + 12710 ∧ t.fsBase = fs ∧ t.regs = r ∧ t.mem = m
      else FailedAt fs sp (r 12) altHi altLo (storeLE 4 m err 11) t) := by
  have full := linked
  have ex := (linked.piece .compare).2
  replace linked := (linked.piece .compare).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 18027 = Piece.compare.base + 298 by decide]
  have null : (err == 0#64) = false := by simpa using some
  have test : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64
      (BitVec.truncate 8 (r 13)))) == 0#64) = !bit := by
    rw [answer]
    cases bit <;> decide
  rcases named with rfl | rfl
  · have other : (BitVec.zeroExtend 64 (BitVec.truncate 32 (word 0x87)) ==
        BitVec.zeroExtend 64 (BitVec.truncate 32 136#64)) = false := by decide
    x86_steps 1 linked ex room [top, frame, opcode, other, Bool.not_false, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl⟩
  · have other : (BitVec.zeroExtend 64 (BitVec.truncate 32 (word 0x88)) ==
        BitVec.zeroExtend 64 (BitVec.truncate 32 136#64)) = true := by decide
    cases bit
    · x86_steps 5 linked ex room [top, frame, opcode, other, test, null, errAt, first, last,
        Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl,
        rfl, rfl, rfl⟩
    · x86_steps 2 linked ex room [top, frame, opcode, other, test, null, errAt, first, last,
        Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Interpreter
