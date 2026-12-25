import BtcLean.Impl.ISA.X86.InterpreterHelpers
import BtcLean.Impl.ISA.X86.InterpreterAnswerPush
import BtcLean.Impl.ISA.X86.InterpreterPopCode

/-!
  # The push of an answer on x86-64

  The copy constructor of a byte vector is inlined into the function
  `vector::push_back`. The handlers call it with one of two static vectors.

  Checked claims:
  * The function writes the header of the new element. A true answer needs a
    block of one byte.
  * It changes only the header, the end of the stack, the new block and its
    own stack.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp vec place stop a b c back guard : Word}
  {r g : Nat → Word} {f : Flags}

/-- The stack slots of the function. -/
def pushSlots : List (Word × Nat) := [(18446744073709551544#64, 8), (18446744073709551560#64, 48)]

/-- Reads of the source after a store to the new header. -/
private theorem sourceRead (away : Apart (place, 24) (a, 24)) (o : Word) (n : Nat)
    (fit : o.toNat + n ≤ 24) (i : Nat) (fit' : i + 8 ≤ 24) (h : Memory) (v : Word) :
    readLE (storeLE n h (place + o) v) (a + BitVec.ofNat 64 i) 8 =
      readLE h (a + BitVec.ofNat 64 i) 8 := by
  have gap := (away.reads.storeField o.toNat n fit).field i 8 fit'
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at gap
  exact gap.read_store _ _

/-- The saved words of the caller. -/
def pushSaved (g : Nat → Word) (guard back : Word) : List (Word × Word) :=
  [(18446744073709551544#64, guard), (18446744073709551560#64, g 3),
    (18446744073709551568#64, g 5), (18446744073709551576#64, g 12),
    (18446744073709551584#64, g 13), (18446744073709551592#64, g 14),
    (18446744073709551600#64, g 15), (18446744073709551608#64, back)]

/-- The prologue saves the registers and finds a free place. -/
theorem helperEnter (helpers : StackHelpers p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp + 18446744073709551608#64)
    (link : readLE m (sp + 18446744073709551608#64) 8 = back)
    (guardAt : readLE m (fs + 40#64) 8 = guard) (readGuard : UserSpan p.readable (fs + 40#64) 8)
    (awayGuard : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 (fs + 40#64) 8)
    (at_ : r 7 = vec) (from_ : r 6 = b) (read : UserSpan p.readable vec 24)
    (last : readLE m (vec + 8#64) 8 = place) (cap : readLE m (vec + 16#64) 8 = stop)
    (some : place ≠ stop) (awayVec : Apart (sp - BitVec.ofNat 64 65760, 67616) (vec, 24)) :
    CheckedArrives p ⟨coreAMD64StackPushBase, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64StackPushBase + 54 ∧ t.fsBase = fs ∧
      t.regs 4 = sp + 18446744073709551520#64 ∧ t.regs 3 = place ∧ t.regs 5 = vec ∧
      t.regs 12 = b ∧ t.regs 6 = b ∧ (∀ j ∈ [13, 14, 15], t.regs j = r j) ∧
      Changes (spots sp pushSlots) m t.mem ∧ Slots t.mem sp (pushSaved r guard back)) := by
  have linked := (helpers .push).1
  have ex := (helpers .push).2
  simp only [Helper.base, Helper.image] at linked ex
  rw [show coreAMD64StackPushBase = coreAMD64StackPushBase + 0 by decide]
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r16 : UserSpan p.readable (vec + 16#64) 8 := read.field 16 8 (by decide)
  have differ : (place == stop) = false := by simpa using some
  have low : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 vec 24 := awayVec.reads
  have v8 := low.field 8 8 (by decide)
  have v16 := low.field 16 8 (by decide)
  x86_steps 8 linked ex room [top, at_, from_, guardAt, last, cap, differ, link,
    StackReads.foreign awayGuard, StackReads.foreign v8, StackReads.foreign v16,
    Bool.false_eq_true, ↓reduceIte]
  refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, from_,
    by simp [put_apply], by spot_changes, ?_⟩
  simp only [Slots, pushSaved, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, List.forall_mem_nil _⟩ <;> x86_norm [link]

/-- The epilogue restores them. -/
theorem helperLeave (helpers : StackHelpers p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp + 18446744073709551520#64) (user : back.toNat < 2 ^ 47)
    (guardAt : readLE m (fs + 40#64) 8 = guard) (readGuard : UserSpan p.readable (fs + 40#64) 8)
    (saved : Slots m sp (pushSaved g guard back)) :
    CheckedArrives p ⟨coreAMD64StackPushBase + 162, r, f, m, fs⟩ (fun t => t.pc = back ∧
      t.regs 4 = sp ∧ (∀ j ∈ calleeSaved, t.regs j = g j) ∧ t.fsBase = fs ∧ t.mem = m) := by
  have linked := (helpers .push).1
  have ex := (helpers .push).2
  simp only [Helper.base, Helper.image] at linked ex
  simp only [Slots, pushSaved, List.forall_mem_cons] at saved
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, -⟩ := saved
  x86_steps 1 linked ex room [top, s0, guardAt, BitVec.sub_self, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  x86_block linked
  simp only [top, BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, BitVec.add_zero, s1,
    s2, s3, s4, s5, s6, s7, calleeSaved_all]
  refine ⟨by stack_access room, by stack_access room, by stack_access room, by stack_access room,
    by stack_access room, by stack_access room, by stack_access room, user, trivial, trivial, ?_⟩
  simp

/-- An empty vector needs no block. -/
theorem helperEmpty (helpers : StackHelpers p m) (_room : StackRoom p 65760 1856 0 sp)
    (at_ : r 3 = place) (vecAt : r 5 = vec)
    (from_ : r 12 = b) (from' : r 6 = b)
    (read : UserSpan p.readable vec 24) (writeVec : UserSpan p.writable vec 24)
    (last : readLE m (vec + 8#64) 8 = place) (write : UserSpan p.writable place 24)
    (apart : Apart (place, 24) (vec, 24)) (source : UserSpan p.readable b 24)
    (awaySource : Apart (place, 24) (b, 24)) (begin_ : readLE m b 8 = a)
    (end_ : readLE m (b + 8#64) 8 = a) :
    CheckedArrives p ⟨coreAMD64StackPushBase + 54, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64StackPushBase + 162 ∧ t.fsBase = fs ∧ t.regs 4 = r 4 ∧
      Changes [(place, 24), (vec + 8#64, 8)] m t.mem ∧
      readLE t.mem place 8 = 0 ∧ readLE t.mem (place + 8#64) 8 = 0 ∧
      readLE t.mem (place + 16#64) 8 = 0 ∧ readLE t.mem (vec + 8#64) 8 = place + 24#64) := by
  have linked := (helpers .push).1
  have ex := (helpers .push).2
  simp only [Helper.base, Helper.image] at linked ex
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have v8 : UserSpan p.writable (vec + 8#64) 8 := writeVec.field 8 8 (by decide)
  have w8 : UserSpan p.writable (place + 8#64) 8 := write.field 8 8 (by decide)
  have w16 : UserSpan p.writable (place + 16#64) 8 := write.field 16 8 (by decide)
  have w0 : UserSpan p.writable place 16 := by simpa using write.field 0 16 (by decide)
  have s8 : UserSpan p.readable (b + 8#64) 8 := source.field 8 8 (by decide)
  have s0 : UserSpan p.readable b 8 := by simpa using source.field 0 8 (by decide)
  have to8 := sourceRead (o := 16#64) (n := 8) (i := 8) awaySource (by decide) (by decide)
  have to0 := sourceRead (o := 16#64) (n := 8) (i := 0) awaySource (by decide) (by decide)
  have at8 := sourceRead (o := 8#64) (n := 8) (i := 8) awaySource (by decide) (by decide)
  have at0 := sourceRead (o := 8#64) (n := 8) (i := 0) awaySource (by decide) (by decide)
  have zero8 := sourceRead (o := 0#64) (n := 8) (i := 8) awaySource (by decide) (by decide)
  have zero0 := sourceRead (o := 0#64) (n := 8) (i := 0) awaySource (by decide) (by decide)
  have end8 := sourceRead (o := 8#64) (n := 8) (i := 8) apart (by decide) (by decide)
  have end16 := sourceRead (o := 16#64) (n := 8) (i := 8) apart (by decide) (by decide)
  have end0 := sourceRead (o := 0#64) (n := 8) (i := 8) apart (by decide) (by decide)
  simp only [BitVec.add_zero] at to0 at0 zero8 zero0 end0
  have few : decide ((0#64 : Word).toInt ≤ (1#64 : Word).toInt) = true := by decide
  have none : ((0#64 : Word) == 1#64) = false := by decide
  have low : BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 := by decide
  x86_steps 10 linked ex _room [at_, vecAt, from_, from', last, begin_, end_, to8, to0, at8, at0,
    zero8,
    zero0, end8, end16, end0, few, none, low, beq_self_eq_true, Bool.not_true, Bool.not_false,
    BitVec.sub_self, Bool.false_eq_true, ↓reduceIte] 162
  have gap : DisjointRead (vec + 8#64) 8 place 24 :=
    (show DisjointRead vec 24 place 24 from apart.symm.reads).storeField 8 8 (by decide)
  have gap0 : DisjointRead (vec + 8#64) 8 place 8 := by simpa using gap.field 0 8 (by decide)
  have gap8 := gap.field 8 8 (by decide)
  have gap16 := gap.field 16 8 (by decide)
  refine ⟨⟨r8, v8⟩, by dsimp only; decide, _, .refl, rfl, rfl, rfl,
    Changes.trans (.wider (r := (place, 24)) ?_) (.behind storeLE_changes), ?_, ?_, ?_,
    StackReads.eight _ _ _⟩
  · field_changes
  · rw [gap0.read_store]
    x86_norm [at_]
  · rw [gap8.read_store]
    x86_norm [at_]
  · rw [gap16.read_store]
    x86_norm [at_]

/-- A vector of one byte asks for a block. -/
theorem helperRequest (helpers : StackHelpers p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp + 18446744073709551520#64) (at_ : r 3 = place) (vecAt : r 5 = vec)
    (from_ : r 12 = b) (from' : r 6 = b) (write : UserSpan p.writable place 24)
    (source : UserSpan p.readable b 24) (begin_ : readLE m b 8 = a)
    (end_ : readLE m (b + 8#64) 8 = a + 1#64) :
    CheckedArrives p ⟨coreAMD64StackPushBase + 54, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes [(place, 24)] m heap ∧
        Calling (sp + 18446744073709551520#64) fs (put (put (put (put r 3 place) 5 vec) 12 b) 13 1)
          heap (HeapService.new).base (coreAMD64StackPushBase + 92) t ∧ t.regs 7 = word 1) := by
  have linked := (helpers .push).1
  have ex := (helpers .push).2
  simp only [Helper.base, Helper.image] at linked ex
  have w16 : UserSpan p.writable (place + 16#64) 8 := write.field 16 8 (by decide)
  have w0 : UserSpan p.writable place 16 := by simpa using write.field 0 16 (by decide)
  have s8 : UserSpan p.readable (b + 8#64) 8 := source.field 8 8 (by decide)
  have s0 : UserSpan p.readable b 8 := by simpa using source.field 0 8 (by decide)
  have long : (a + 1#64 == a) = false := by simp
  have size : a + (1#64 + -a) = 1#64 := by bv_omega
  have plus : decide ((1#64 : Word).toInt < 0) = false := by decide
  x86_steps 5 linked ex room [top, at_, vecAt, from_, from', begin_, end_, long, size, plus,
    Bool.false_eq_true, ↓reduceIte]
  have built : Changes [(place, 24)] m (storeLE 8 (storeLE 8 (storeLE 8 m (place + 16#64) 0#64)
      place 0#64) (place + 8#64) 0#64) := by field_changes
  refine ⟨by dsimp only; decide, _, .refl, _, built, ⟨by dsimp only [HeapService.base]; decide, rfl,
    ?_, ?_, ?_⟩, rfl⟩
  · rw [linkSlot_eq, BitVec.add_assoc]
    rfl
  · rw [linkSlot_eq, BitVec.add_assoc]
    rfl
  · simp [calleeSaved, put_apply, at_, vecAt, from_]

/-- The block goes into the header and gets the byte. -/
theorem helperStore (helpers : StackHelpers p m) (_room : StackRoom p 65760 1856 0 sp)
    (block : r 0 = c) (at_ : r 3 = place) (vecAt : r 5 = vec) (from_ : r 12 = b) (size : r 13 = 1)
    (read : UserSpan p.readable vec 24) (writeVec : UserSpan p.writable vec 24)
    (last : readLE m (vec + 8#64) 8 = place) (write : UserSpan p.writable place 24)
    (apart : Apart (place, 24) (vec, 24)) (into : UserSpan p.writable c 1)
    (source : UserSpan p.readable b 24) (awaySource : Apart (place, 24) (b, 24))
    (begin_ : readLE m b 8 = a) (end_ : readLE m (b + 8#64) 8 = a + 1#64)
    (contents : UserSpan p.readable a 1) (awayBlock : Apart (c, 1) (vec, 24)) :
    CheckedArrives p ⟨coreAMD64StackPushBase + 92, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes [(place, 24)] m heap ∧ readLE heap place 8 = c ∧
      readLE heap (place + 16#64) 8 = c + 1#64 ∧
      Changes [(place + 8#64, 8), (vec + 8#64, 8)] (storeLE 1 heap c (readLE heap a 1)) t.mem ∧
      t.pc = coreAMD64StackPushBase + 162 ∧ t.fsBase = fs ∧ t.regs 4 = r 4 ∧
      readLE t.mem (place + 8#64) 8 = c + 1#64 ∧ readLE t.mem (vec + 8#64) 8 = place + 24#64) := by
  have linked := (helpers .push).1
  have ex := (helpers .push).2
  simp only [Helper.base, Helper.image] at linked ex
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have v8 : UserSpan p.writable (vec + 8#64) 8 := writeVec.field 8 8 (by decide)
  have w8 : UserSpan p.writable (place + 8#64) 8 := write.field 8 8 (by decide)
  have w16 : UserSpan p.writable (place + 16#64) 8 := write.field 16 8 (by decide)
  have w0 : UserSpan p.writable place 16 := by simpa using write.field 0 16 (by decide)
  have s8 : UserSpan p.readable (b + 8#64) 8 := source.field 8 8 (by decide)
  have s0 : UserSpan p.readable b 8 := by simpa using source.field 0 8 (by decide)
  have to8 := sourceRead (o := 16#64) (n := 8) (i := 8) awaySource (by decide) (by decide)
  have to0 := sourceRead (o := 16#64) (n := 8) (i := 0) awaySource (by decide) (by decide)
  have at8 := sourceRead (o := 8#64) (n := 8) (i := 8) awaySource (by decide) (by decide)
  have at0 := sourceRead (o := 8#64) (n := 8) (i := 0) awaySource (by decide) (by decide)
  have zero8 := sourceRead (o := 0#64) (n := 8) (i := 8) awaySource (by decide) (by decide)
  have zero0 := sourceRead (o := 0#64) (n := 8) (i := 0) awaySource (by decide) (by decide)
  have end8 := sourceRead (o := 8#64) (n := 8) (i := 8) apart (by decide) (by decide)
  have end16 := sourceRead (o := 16#64) (n := 8) (i := 8) apart (by decide) (by decide)
  have end0 := sourceRead (o := 0#64) (n := 8) (i := 8) apart (by decide) (by decide)
  simp only [BitVec.add_zero] at to0 at0 zero8 zero0 end0
  have endC (h : Memory) (v : Word) :
      readLE (storeLE 1 h c v) (vec + 8#64) 8 = readLE h (vec + 8#64) 8 :=
    (awayBlock.mono_right (vecField vec)).reads.read_store _ _
  have span : a + (1#64 + -a) = 1#64 := by bv_omega
  have few : decide ((1#64 : Word).toInt ≤ (1#64 : Word).toInt) = true := by decide
  x86_steps 8 linked ex _room [block, at_, vecAt, from_, size, last, begin_, end_, to8, to0, at8,
    at0,
    zero8, zero0, end8, end16, end0, span, few, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte] 162
  have built : Changes [(place, 24)] m (storeLE 8 (storeLE 8 (storeLE 8 m (place + 16#64)
      (1#64 + c)) place c) (place + 8#64) c) := by field_changes
  have gap' : DisjointRead (vec + 8#64) 8 (place + 8#64) 8 :=
    ((show DisjointRead vec 24 place 24 from apart.symm.reads).storeField 8 8 (by decide)).field 8 8
      (by decide)
  refine ⟨⟨r8, v8⟩, by dsimp only; decide, _, .refl, _, built, ?_, ?_, ?_, rfl, rfl, rfl, ?_, ?_⟩
  · x86_norm [at_]
  · x86_norm [at_]
    exact BitVec.add_comm _ _
  · exact (Changes.store List.mem_cons_self (off := 0) (by decide) (by simp) _ _).trans
      (.store (List.mem_cons_of_mem _ List.mem_cons_self) (off := 0) (by decide) (by simp) _ _)
  · exact (gap'.read_store _ _).trans (StackReads.eight _ _ _)
  · refine (StackReads.eight _ _ _).trans ?_
    simp only [endC, end8, end16, end0, last]

end BtcLean.Impl.ISA.X86.Interpreter
