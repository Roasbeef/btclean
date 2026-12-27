import BtcLean.Impl.ISA.X86.InterpreterAnswerCode
import BtcLean.Impl.ISA.X86.InterpreterClosedWord
import BtcLean.Impl.ISA.X86.InterpreterSlice

/-!
  # The push of OP_WITHIN on x86-64

  The handler copies one of the two static answers to the end of the stack.
  Three elements have just been removed, so there is room.

  Checked claims:
  * `withinSelect`: a true answer requests a block of one byte. A false one
    gets an empty header.
  * `withinStore`: the block gets the byte of the static vector.
  * `withinEnd`: the header is completed, the end of the stack moves and the
    elements are counted.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

private def mainRaw := isa_region coreAMD64EvalScript 14558 210
private def farRaw := isa_region coreAMD64EvalScript 14794 16

private def mainCode := mainRaw.val
private def farCode := farRaw.val

private def mainPart : Slice := ⟨14558, mainCode, _, by decide +kernel, mainRaw.property⟩
private def farPart : Slice := ⟨14794, farCode, _, by decide +kernel, farRaw.property⟩

variable {p : Permissions} {m : Memory} {fs sp vec out place stop a b altHi altLo : Word}
  {r : Nat → Word} {f : Flags} {bit : Bool} {count len : Nat}

/-- The header is completed, and the elements are counted. -/
theorem withinEnd (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (at_ : r 3 = place) (block : r 1 = b)
    (size : r 13 = word len) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (read : UserSpan p.readable vec 24) (writeVec : UserSpan p.writable vec 24)
    (first : readLE m vec 8 = out) (last : readLE m (vec + 8#64) 8 = place)
    (place_ : place = out + word (24 * count)) (small : count ≤ 8000511)
    (alt : readLE m (sp + 320#64) 8 = altLo) (altEnd : readLE m (sp + 328#64) 8 = altHi)
    (write : UserSpan p.writable place 24)
    (away : Apart (place, 24) (sp - BitVec.ofNat 64 65760, 67616))
    (apart : Apart (place, 24) (vec, 24)) (awayVec : Apart (sp + 56#64, 8) (vec, 24))
    (awaySlot : Apart (sp + 56#64, 8) (place, 24)) :
    CheckedArrives p ⟨evalEntry + 14692, r, f, m, fs⟩ (fun t =>
      (t.pc = evalEntry + 684 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840#64 ∧
        t.regs 12 = r 12) ∧ t.regs 13 = altHi ∧ t.regs 15 = altLo ∧
      t.regs 2 = word (count + 1) ∧
      Changes [(place + 8#64, 8), (vec + 8#64, 8), (sp + 56#64, 8)] m t.mem ∧
      readLE t.mem (place + 8#64) 8 = b + word len ∧
      readLE t.mem (vec + 8#64) 8 = place + 24#64) := by
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have v8 : UserSpan p.writable (vec + 8#64) 8 := writeVec.field 8 8 (by decide)
  have w8 : UserSpan p.writable (place + 8#64) 8 := write.field 8 8 (by decide)
  have far : DisjointRead place 24 (sp - BitVec.ofNat 64 65760) 67616 := away.reads
  have vecRead (o x : Word) (k : Nat) (h : Memory) (v : Word) (fit : o.toNat + 8 ≤ 24)
      (gap : Apart (x, k) (vec, 24)) :
      readLE (storeLE k h x v) (vec + o) 8 = readLE h (vec + o) 8 := by
    have := (show DisjointRead x k vec 24 from gap.reads).field o.toNat 8 fit
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    exact this.read_store _ _
  have gapP : Apart (place + 8#64, 8) (vec, 24) := apart.mono (vecField place)
  have p8 (h : Memory) (v : Word) := vecRead 8#64 _ 8 h v (by decide) gapP
  have p0 (h : Memory) (v : Word) := vecRead 0#64 _ 8 h v (by decide) gapP
  have s0 (h : Memory) (v : Word) := vecRead 0#64 _ 8 h v (by decide) awayVec
  simp only [BitVec.add_zero] at p0 s0
  have ended : place + 24#64 = out + word (24 * (count + 1)) := by
    rw [place_, BitVec.add_assoc]
    exact congrArg (out + ·) (Counts.add (24 * count) 24)
  have headers := headerCount (out := out) (count := count + 1) (by omega)
  refine enterSlice mainPart mainCode 134 linked rfl (by decide) fun code ex => ?_
  x86_steps 4 code ex room [top, frame, at_, block, size, alt, altEnd,
    StackReads.beyond far, StackReads.beyondTop far, vecAt, p8, p0, s0, first, last, ended, headers]
  refine ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, top, frame, rfl⟩, rfl, rfl,
    rfl, ?_, ?_, StackReads.eight _ _ _⟩
  · exact ((Changes.store List.mem_cons_self (off := 0) (by decide) (by simp) _ _).trans
      (.store (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (off := 0)
        (by decide) (by simp) _ _)).trans (.store (List.mem_cons_of_mem _ List.mem_cons_self)
          (off := 0) (by decide) (by simp) _ _)
  · have gapV : DisjointRead (vec + 8#64) 8 (place + 8#64) 8 :=
      ((apart.symm.mono (vecField vec)).mono_right (vecField place)).reads
    have gapS : DisjointRead (sp + 56#64) 8 (place + 8#64) 8 :=
      (awaySlot.mono_right (vecField place)).reads
    exact (gapV.read_store _ _).trans ((gapS.read_store _ _).trans (StackReads.eight _ _ _))

/-- The header of the static vector survives a store to the new place. -/
private theorem static_kept (away : Apart (place, 24) (stop, 24)) (o i : Word) (k : Nat)
    (h : Memory) (v : Word) (fit : o.toNat + k ≤ 24) (fit' : i.toNat + 8 ≤ 24) :
    readLE (storeLE k h (place + o) v) (stop + i) 8 = readLE h (stop + i) 8 := by
  have gap := (away.reads.storeField o.toNat k fit).field i.toNat 8 fit'
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq] at gap
  exact gap.read_store _ _

/-- The static vector is selected. A true answer needs a block. -/
theorem withinSelect (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (at_ : r 3 = place)
    (answer : (r 13).truncate 8 = if bit then 1#8 else 0#8)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (cap : readLE m (vec + 16#64) 8 = stop) (some : place ≠ stop)
    (write : UserSpan p.writable place 24)
    (source : UserSpan p.readable (answerAt bit) 24)
    (awaySource : Apart (place, 24) (answerAt bit, 24))
    (begin_ : readLE m (answerAt bit) 8 = a)
    (end_ : readLE m (answerAt bit + 8#64) 8 = a + word (answerSize bit)) :
    CheckedArrives p ⟨evalEntry + 14558, r, f, m, fs⟩ (fun t =>
      if bit then ∃ heap g, Changes [(place, 24)] m heap ∧
        Calling sp fs g heap (HeapService.new).base (evalEntry + 14639) t ∧ t.regs 7 = word 1 ∧
        g 3 = place ∧ g 5 = sp + 1840#64 ∧ g 12 = r 12 ∧ g 13 = answerAt true ∧ g 14 = 1
      else (t.pc = evalEntry + 14692 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧
        t.regs 5 = sp + 1840#64 ∧ t.regs 12 = r 12) ∧ t.regs 3 = place ∧ t.regs 1 = 0 ∧
        t.regs 13 = word 0 ∧ Changes [(place, 24)] m t.mem ∧ readLE t.mem place 8 = 0 ∧
        readLE t.mem (place + 16#64) 8 = 0) := by
  have r16 : UserSpan p.readable (vec + 16#64) 8 := read.field 16 8 (by decide)
  have w16 : UserSpan p.writable (place + 16#64) 8 := write.field 16 8 (by decide)
  have w0 : UserSpan p.writable place 16 := by simpa using write.field 0 16 (by decide)
  have s8 : UserSpan p.readable (answerAt bit + 8#64) 8 := source.field 8 8 (by decide)
  have s0 : UserSpan p.readable (answerAt bit) 8 := by simpa using source.field 0 8 (by decide)
  have differ : (place == stop) = false := by simpa using some
  have test : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64
      (BitVec.truncate 8 (r 13)))) == 0#64) = !bit := by
    rw [answer]
    cases bit <;> decide
  have zero (h : Memory) (v : Word) (k : Nat) (fit : k ≤ 24) :
      readLE (storeLE k h place v) (answerAt bit) 8 = readLE h (answerAt bit) 8 := by
    simpa using static_kept awaySource 0 0 k h v (by simpa using fit) (by decide)
  have zero8 (h : Memory) (v : Word) (k : Nat) (fit : k ≤ 24) :
      readLE (storeLE k h place v) (answerAt bit + 8#64) 8 = readLE h (answerAt bit + 8#64) 8 := by
    simpa using static_kept awaySource 0 8 k h v (by simpa using fit) (by decide)
  have at16 (h : Memory) (v : Word) :=
    static_kept awaySource 16#64 0#64 8 h v (by decide) (by decide)
  have both16 (h : Memory) (v : Word) :=
    static_kept awaySource 16#64 8#64 8 h v (by decide) (by decide)
  have at8 (h : Memory) (v : Word) :=
    static_kept awaySource 8#64 0#64 8 h v (by decide) (by decide)
  have both8 (h : Memory) (v : Word) :=
    static_kept awaySource 8#64 8#64 8 h v (by decide) (by decide)
  simp only [BitVec.add_zero] at at16 at8
  have whole := linked
  refine enterSlice mainPart mainCode 0 linked rfl (by decide) fun code ex => ?_
  cases bit
  · have at_false : mainPart.base + 8007634#64 = answerAt false := by decide
    rw [show word (answerSize false) = 0#64 from rfl, BitVec.add_zero] at end_
    x86_block code 21
    x86_norm [test, at_false, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    x86_steps 4 code ex room [top, frame, at_, vecAt, cap, differ, zero, zero8, at16, both16,
      begin_, end_, beq_self_eq_true, BitVec.add_right_neg, Bool.false_eq_true, ↓reduceIte]
    have built : Changes [(place, 24)] m (storeLE 8 (storeLE 8 (storeLE 8 m (place + 16#64) 0#64)
        place 0#64) (place + 8#64) 0#64) := by field_changes
    have begin' : readLE (storeLE 8 (storeLE 8 (storeLE 8 m (place + 16#64) 0#64) place 0#64)
        (place + 8#64) 0#64) (answerAt false) 8 = a := by
      rw [at8, zero _ _ _ (by decide), at16, begin_]
    have end' : readLE (storeLE 8 (storeLE 8 (storeLE 8 m (place + 16#64) 0#64) place 0#64)
        (place + 8#64) 0#64) (answerAt false + 8#64) 8 = a := by
      rw [both8, zero8 _ _ _ (by decide), both16, end_]
    generalize storeLE 8 (storeLE 8 (storeLE 8 m (place + 16#64) 0#64) place 0#64)
      (place + 8#64) 0#64 = h1 at *
    have now := whole.changes built (List.forall_mem_singleton.mpr write)
    refine enterSlice farPart farCode 0 now rfl (by decide) fun code ex => ?_
    x86_steps 1 code ex room [top, frame, at_]
    refine enterSlice mainPart mainCode 84 now rfl (by decide) fun code ex => ?_
    have few : decide ((0#64 : Word).toInt ≤ (1#64 : Word).toInt) = true := by decide
    have low : BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 := by decide
    x86_steps 3 code ex room [top, frame, at_, zero, zero8, at16, both16, at8, both8, begin', end',
      low, few, BitVec.add_right_neg, ↓reduceIte]
    have more : Changes [(place, 24)] h1 (storeLE 8 (storeLE 8 (storeLE 8 h1 (place + 16#64) 0#64)
        place 0#64) (place + 8#64) 0#64) := by field_changes
    have head0 : readLE (storeLE 8 (storeLE 8 (storeLE 8 h1 (place + 16#64) 0#64) place 0#64)
        (place + 8#64) 0#64) place 8 = 0#64 := by x86_norm [at_]
    have head16 : readLE (storeLE 8 (storeLE 8 (storeLE 8 h1 (place + 16#64) 0#64) place 0#64)
        (place + 8#64) 0#64) (place + 16#64) 8 = 0#64 := by x86_norm [at_]
    generalize storeLE 8 (storeLE 8 (storeLE 8 h1 (place + 16#64) 0#64) place 0#64)
      (place + 8#64) 0#64 = h2 at *
    have now := now.changes more (List.forall_mem_singleton.mpr write)
    refine enterSlice farPart farCode 7 now rfl (by decide) fun code ex => ?_
    have none : ((0#64 : Word) == 1#64) = false := by decide
    x86_steps 1 code ex room [top, frame, at_, none, Bool.not_false, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, top, frame, rfl⟩, at_, rfl,
      rfl, built.trans more, head0, head16⟩
  · have at_true : mainPart.base + 8007602#64 = answerAt true := by decide
    rw [show word (answerSize true) = 1#64 from rfl] at end_
    have long : (a + 1#64 == a) = false := by simp
    have size : a + (1#64 + -a) = 1#64 := by bv_omega
    have plus : decide ((1#64 : Word).toInt < 0) = false := by decide
    x86_block code 21
    x86_norm [test, at_true, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    x86_steps 6 code ex room [top, frame, at_, vecAt, cap, differ, zero, zero8, at16, both16,
      begin_, end_, long, size, plus, Bool.false_eq_true, ↓reduceIte]
    have built : Changes [(place, 24)] m (storeLE 8 (storeLE 8 (storeLE 8 m (place + 16#64) 0#64)
        place 0#64) (place + 8#64) 0#64) := by field_changes
    exact ⟨by dsimp only; decide, _, .refl, _, _, built, ⟨by dsimp only [HeapService.base]; decide,
      rfl, by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, fun _ _ => rfl⟩, rfl, at_, frame,
      rfl, rfl, rfl⟩

/-- The new block goes into the header and gets the byte. -/
theorem withinStore (linked : Linked p m) (_room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (at_ : r 3 = place) (block : r 0 = b)
    (source_ : r 13 = answerAt true) (size : r 14 = 1)
    (write : UserSpan p.writable place 24) (into : UserSpan p.writable b 1)
    (source : UserSpan p.readable (answerAt true) 24)
    (awaySource : Apart (place, 24) (answerAt true, 24))
    (begin_ : readLE m (answerAt true) 8 = a)
    (end_ : readLE m (answerAt true + 8#64) 8 = a + 1#64) (from_ : UserSpan p.readable a 1) :
    CheckedArrives p ⟨evalEntry + 14639, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes [(place, 24)] m heap ∧ readLE heap place 8 = b ∧
      readLE heap (place + 16#64) 8 = b + 1#64 ∧ t.mem = storeLE 1 heap b (readLE heap a 1) ∧
      (t.pc = evalEntry + 14692 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840#64 ∧
        t.regs 12 = r 12) ∧ t.regs 3 = place ∧ t.regs 1 = b ∧ t.regs 13 = word 1) := by
  have w16 : UserSpan p.writable (place + 16#64) 8 := write.field 16 8 (by decide)
  have w0 : UserSpan p.writable place 16 := by simpa using write.field 0 16 (by decide)
  have s8 : UserSpan p.readable (answerAt true + 8#64) 8 := source.field 8 8 (by decide)
  have s0 : UserSpan p.readable (answerAt true) 8 := by simpa using source.field 0 8 (by decide)
  have zero (h : Memory) (v : Word) (k : Nat) (fit : k ≤ 24) :
      readLE (storeLE k h place v) (answerAt true) 8 = readLE h (answerAt true) 8 := by
    simpa using static_kept awaySource 0 0 k h v (by simpa using fit) (by decide)
  have zero8 (h : Memory) (v : Word) (k : Nat) (fit : k ≤ 24) : readLE (storeLE k h place v)
      (answerAt true + 8#64) 8 = readLE h (answerAt true + 8#64) 8 := by
    simpa using static_kept awaySource 0 8 k h v (by simpa using fit) (by decide)
  have at16 (h : Memory) (v : Word) :=
    static_kept awaySource 16#64 0#64 8 h v (by decide) (by decide)
  have both16 (h : Memory) (v : Word) :=
    static_kept awaySource 16#64 8#64 8 h v (by decide) (by decide)
  have at8 (h : Memory) (v : Word) :=
    static_kept awaySource 8#64 0#64 8 h v (by decide) (by decide)
  have both8 (h : Memory) (v : Word) :=
    static_kept awaySource 8#64 8#64 8 h v (by decide) (by decide)
  simp only [BitVec.add_zero] at at16 at8
  have whole := linked
  have span : a + (1#64 + -a) = 1#64 := by bv_omega
  have few : decide ((1#64 : Word).toInt ≤ (1#64 : Word).toInt) = true := by decide
  refine enterSlice mainPart mainCode 81 linked rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex _room [top, frame, at_, source_, size, block, zero, zero8, at8, at16, both8,
    both16, begin_, end_, span, few, ↓reduceIte]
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
  have now := whole.changes built (List.forall_mem_singleton.mpr write)
  refine enterSlice farPart farCode 7 now rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex _room [top, frame, at_, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, h1, built, head0, head16, rfl,
    ⟨by dsimp only; decide, rfl, top, frame, rfl⟩, at_, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Interpreter
