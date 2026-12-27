import BtcLean.Impl.ISA.SameStore
import BtcLean.Impl.ISA.X86.InterpreterCopySteps
import BtcLean.Impl.ISA.X86.InterpreterInlinePop
import BtcLean.Impl.ISA.X86.InterpreterMoveSite
import BtcLean.Impl.ISA.X86.InterpreterMultiCounts

/-!
  # The moves of OP_ROLL on x86-64

  After the copy OP_ROLL removes the element. A loop moves each header above
  it down by one place. The last header then leaves the stack.

  Checked claims:
  * The machine steps of the loop and of the code before and after it.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

private def rollRaw := isa_region coreAMD64EvalScript 13364 204
private def rollCode := rollRaw.val
private def rollPart : Slice := ⟨13364, rollCode, _, by decide +kernel, rollRaw.property⟩

variable {p : Permissions} {m : Memory} {fs sp vec out head a : Word} {r g : Nat → Word}
  {f : Flags} {count cap i n : Nat}

/-- The registers in the loop. RBX has the header at place `i`, which moves
next, and R14 has the number of headers that still have to move. -/
def rollRegs (r : Nat → Word) (vec out : Word) (i n : Nat) : Nat → Word :=
  put (put (put r 15 vec) 14 (word n)) 3 (out + word (24 * i))

/-- What holds after the loop. R13 has the end of the stack. -/
def Rolled (r : Nat → Word) (fs sp stop : Word) (m : Memory) (t : State) : Prop :=
  t.pc = evalEntry + 13499 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = r 5 ∧
    t.regs 12 = r 12 ∧ t.regs 13 = stop ∧ t.mem = m

/-- The code before the loop. Without a header to move it skips the loop. -/
theorem rollEnter (b : Body p m sp vec out (count + n) cap) (top : r 4 = sp)
    (frame : r 5 = sp + 1840#64) (index : r 3 = word n)
    (place : r 13 = out + word (24 * (count + n))) :
    CheckedArrives p ⟨evalEntry + 13364, r, f, m, fs⟩ (fun t =>
      if n = 0 then Rolled r fs sp (out + word (24 * (count + n))) m t
      else Reached fs sp (rollRegs r vec out count n) 13423 m t ∧ t.regs 16 = 0#64 ∧
        t.regs 17 = 0#64) := by
  have fits := b.fits
  have small := b.small
  have vecAt := b.vecAt
  have room := b.room
  have wide : BitVec.signExtend 64 (BitVec.truncate 32 (word n)) = word n := by
    have value : (word n).toNat = n := Counts.value (by omega)
    rw [BitVec.signExtend_eq_setWidth_of_msb_false]
    · exact Counts.low (by omega)
    · rw [BitVec.msb_eq_decide]
      simp
      omega
  have bytes := headerBytes n
  have back : word (24 * (count + n)) + -word (24 * n) = word (24 * count) := by
    rw [Multi.fromEnd' (by omega)]
    congr 1
    omega
  have test := (placeFull (out := out) (count := count) (cap := count + n) (by omega)
    (by omega)).2
  rw [BEq.comm] at test
  refine enterSlice rollPart rollCode 0 b.linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [index, place, wide, bytes, back, test]
  by_cases none : n = 0
  · subst none
    simp only [Nat.add_zero, decide_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top,
      by simp [put_apply], by simp [put_apply], by simpa [put_apply] using place, rfl⟩
  · have positive : decide ((word (24 * n)).toInt ≤ 0) = false := by
      refine decide_eq_false ?_
      rw [BitVec.toInt_eq_toNat_of_lt (by rw [Counts.value (by omega)]; omega),
        Counts.value (by omega)]
      omega
    simp only [none, show ¬count = count + n by omega, decide_false, Bool.false_eq_true,
      ↓reduceIte]
    x86_steps 1 code ex room [Multi.quotient (n := n) (by omega), BitVec.and_self, positive,
      Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 code ex room [frame, vecAt] 59
    exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, top,
      by simp [calleeSaved, put_apply, rollRegs], rfl⟩, by simp [put_apply], by simp [put_apply]⟩

/-- The code moves one header down by one place. -/
theorem rollMove : MoveCode (24 * 1) 13423 13478 13474 := by
  intro p m fs sp dst a0 b0 b1 b2 c r f linked room R W top at_ z0 z1 h0 h2 h3 h4 h5
  simp only [word, Nat.reduceMul, BitVec.add_assoc, BitVec.reduceAdd] at R W at_ h3 h4 h5 ⊢
  have R0 : UserSpan p.readable dst 8 := by simpa using R.field 0 8 (by decide)
  have R2 : UserSpan p.readable (dst + 16#64) 8 := R.field 16 8 (by decide)
  have R3 : UserSpan p.readable (dst + 24#64) 16 := R.field 24 16 (by decide)
  have R5 : UserSpan p.readable (dst + 40#64) 8 := R.field 40 8 (by decide)
  have W0 : UserSpan p.writable dst 16 := by simpa using W.field 0 16 (by decide)
  have W2 : UserSpan p.writable (dst + 16#64) 8 := W.field 16 8 (by decide)
  have W3 : UserSpan p.writable (dst + 24#64) 16 := W.field 24 16 (by decide)
  have W5 : UserSpan p.writable (dst + 40#64) 8 := W.field 40 8 (by decide)
  refine enterSlice rollPart rollCode 59 linked rfl (by decide) fun code ex => ?_
  x86_steps 4 code ex room [at_, z0, z1, h0, h2, h3, h4, h5]
  generalize heapEq : storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m
    (dst + 24#64) 0#64) (dst + 32#64) 0#64) (dst + 40#64) 0#64) (dst + 16#64) b2) dst b0)
    (dst + 8#64) b1 = heap at *
  have built : Changes ((dst, 24) :: (dst + 24#64, 24) :: spots sp []) m heap := by
    rw [← heapEq]
    repeat first
      | with_reducible exact Changes.refl
      | with_reducible refine objectStore ?_ _ (by decide)
      | with_reducible refine objectStoreFirst ?_ (by decide)
      | with_reducible refine secondStore ?_ _ (by decide)
  have fields : (readLE heap dst 8 = b0 ∧ readLE heap (dst + 8#64) 8 = b1 ∧
      readLE heap (dst + 16#64) 8 = b2) ∧ readLE heap (dst + 24#64) 8 = 0#64 ∧
      readLE heap (dst + 32#64) 8 = 0#64 ∧ readLE heap (dst + 40#64) 8 = 0#64 := by
    rw [← heapEq]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> x86_norm [BitVec.add_zero]
  by_cases none : a0 = 0#64
  · subst none
    x86_steps 1 code ex room [beq_self_eq_true, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, _, built, fields.1, fields.2, ?_⟩
    exact ⟨⟨by dsimp only; decide, rfl, top, by simp [calleeSaved, put_apply], rfl⟩,
      by simp [put_apply, z0], by simp [put_apply, z1]⟩
  · have some' : (a0 == 0#64) = false := by simpa using none
    x86_steps 2 code ex room [some', Bool.false_eq_true, ↓reduceIte, top, spanBack]
    refine ⟨by dsimp only; decide, _, .refl, _, built, fields.1, fields.2, ?_⟩
    rw [ite_eq_right none]
    exact ⟨⟨by dsimp only [HeapService.base]; decide, rfl, by rw [linkSlot_eq]; rfl,
      by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl, rfl⟩

/-- The code after the release. -/
theorem rollBack : MoveBack 13474 13478 := by
  intro p m fs sp r g f linked top kept
  refine enterSlice rollPart rollCode 110 linked rfl (by decide) fun code ex => ?_
  x86_block code 114
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, top,
    by simpa [calleeSaved, put_apply] using kept, rfl⟩, by simp [put_apply], by simp [put_apply]⟩

/-- The loop goes on to the next header or ends. -/
theorem rollNext (b : Body p m sp vec out count cap) (top : r 4 = sp)
    (frame : g 5 = sp + 1840#64)
    (kept : ∀ j ∈ calleeSaved, r j = rollRegs g vec out i (n + 1) j) (small : n < 8000512)
    (z0 : r 16 = 0#64) (z1 : r 17 = 0#64) :
    CheckedArrives p ⟨evalEntry + 13478, r, f, m, fs⟩ (fun t =>
      if n = 0 then Rolled g fs sp (out + word (24 * count)) m t
      else Reached fs sp (rollRegs g vec out (i + 1) n) 13423 m t ∧ t.regs 16 = 0#64 ∧
        t.regs 17 = 0#64) := by
  have room := b.room
  have vecAt := b.vecAt
  have last := b.last
  have r8 : UserSpan p.readable (vec + 8#64) 8 := b.readVec.field 8 8 (by decide)
  have same := kept
  split_regs same rollRegs
  obtain ⟨q3, q5, q12, q13, q14, q15⟩ := same
  refine enterSlice rollPart rollCode 114 b.linked rfl (by decide) fun code ex => ?_
  have next := end_of (k := 1) (head := out + word (24 * i)) rfl
  have less : word (n + 1) + 18446744073709551615#64 = word n := by
    rw [← Counts.add, BitVec.add_assoc]
    exact BitVec.add_zero _
  have test : (word (n + 1) == 1#64) = decide (n = 0) := by
    refine Bool.eq_iff_iff.mpr ?_
    rw [beq_iff_eq, decide_eq_true_iff]
    refine ⟨fun eq => ?_, fun eq => by subst eq; rfl⟩
    have := congrArg BitVec.toNat eq
    rw [Counts.value (by omega)] at this
    change n + 1 = 1 at this
    omega
  rw [show word (24 * 1) = 24#64 from rfl, BitVec.add_assoc] at next
  by_cases none : n = 0
  · subst none
    simp only [↓reduceIte]
    x86_steps 3 code ex room [q3, q14, q15, less, test, decide_true, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, q5, frame, vecAt, store_same vecAt, last] 135
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top,
      by simp [put_apply, q5], by simp [put_apply, q12], by simp [put_apply], rfl⟩
  · simp only [none, ↓reduceIte]
    x86_steps 1 code ex room [q3, q14, ← next, less, test, none, decide_false, Bool.not_false,
      ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, top,
      by simp [calleeSaved, put_apply, rollRegs, q5, q12, q13, q15], rfl⟩,
      by simp [put_apply, z0], by simp [put_apply, z1]⟩

/-- The last header leaves the stack. -/
theorem rollPop {c : Nat} (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (write : UserSpan p.writable vec 24) (place : r 13 = head + 24#64)
    (source : UserSpan p.readable head 24) (apart : Apart (vec, 24) (head, 24))
    (begin_ : readLE m head 8 = a) (stop_ : readLE m (head + 16#64) 8 = a + word c) :
    Removal p sp fs vec out head a c (fun t => t.pc = evalEntry + 13098 ∧ t.fsBase = fs ∧
      t.regs 4 = sp ∧ t.regs 5 = sp + 1840#64 ∧ t.regs 12 = r 12 ∧ t.regs 13 = head)
      ⟨evalEntry + 13499, r, f, m, fs⟩ := by
  have w8 : UserSpan p.writable (vec + 8#64) 8 := write.field 8 8 (by decide)
  have s16 : UserSpan p.readable (head + 16#64) 8 := source.field 16 8 (by decide)
  have s0 : UserSpan p.readable head 8 := by simpa using source.field 0 8 (by decide)
  have gap : DisjointRead (vec + 8#64) 8 (head + 16#64) 8 :=
    ((show DisjointRead vec 24 head 24 from apart.reads).storeField 8 8 (by decide)).field 16 8
      (by decide)
  have built : Changes [(vec + 8#64, 8)] m (storeLE 8 m (vec + 8#64) head) := storeLE_changes
  refine enterSlice rollPart rollCode 135 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, frame, vecAt, place, begin_]
  by_cases none : a = 0#64
  · subst none
    x86_steps 2 code ex room [beq_self_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, _, built, StackReads.eight _ _ _,
      ⟨by dsimp only; decide, rfl, top, by simp [put_apply, frame], by simp [put_apply],
        by simp [put_apply]⟩, rfl⟩
  · have some' : (a == 0#64) = false := by simpa using none
    x86_steps 2 code ex room [top, some', place, gap.read_store, stop_, Counts.span,
      Counts.distance, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, _, built, StackReads.eight _ _ _, ?_⟩
    rw [ite_eq_right (show ¬a = 0#64 from none)]
    refine ⟨put r 3 vec, evalEntry + 13535, ⟨by dsimp only [HeapService.base]; decide, rfl,
      by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩,
      by decide, rfl, rfl, ?_⟩
    intro v site linkedV _ _ lastV
    obtain ⟨pcV, rV, fV, mV, fsV⟩ := v
    obtain ⟨pcE, topV, keptV, tlsV, -⟩ := site
    dsimp only at *
    subst pcE tlsV
    have regs := calleeSaved_all.mp keptV
    have q3 : rV 3 = vec := regs.1
    have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
    refine enterSlice rollPart rollCode 171 linkedV rfl (by decide) fun code ex => ?_
    x86_steps 1 code ex room [q3, lastV]
    exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, topV,
      by simpa [put_apply, frame] using regs.2.1, by simpa [put_apply] using regs.2.2.1,
      by simp [put_apply]⟩, rfl⟩

end BtcLean.Impl.ISA.X86.Interpreter
