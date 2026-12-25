import BtcLean.Impl.ISA.X86.InterpreterBody
import BtcLean.Impl.ISA.X86.InterpreterDupCode
import BtcLean.Impl.ISA.X86.InterpreterExits
import BtcLean.Impl.ISA.X86.InterpreterRestacked

/-!
  # The code of OP_NIP on x86-64

  OP_NIP removes the second element. The code moves the header of the top
  element over the header below it, releases the block of the element that
  was there, and removes the cleared header at the top.

  Checked claims:
  * Too few elements lead to the exit for a missing operand.
  * The machine steps before and after the release.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp vec out err altHi altLo head : Word}
  {r : Nat → Word} {f : Flags} {count cap : Nat}

private def nipRaw := isa_region coreAMD64EvalScript 6914 189
private def nipCode := nipRaw.val
private def nipPart : Slice := ⟨6914, nipCode, _, by decide +kernel, nipRaw.property⟩

/-- OP_NIP finds fewer than two elements. -/
theorem nipFew (b : Body p m sp vec out count cap) (frame : r 5 = sp + 1840#64)
    (few : count ≤ 1) :
    CheckedArrives p ⟨evalEntry + 6914, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 11129 ∧ t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧
      t.fsBase = fs ∧ Changes (spots sp [(56#64, 8)]) m t.mem) := by
  obtain ⟨linked, room, vecAt, read, -, away, first, last, -, fits, small, -, -, -, -⟩ := b
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have test := fewBytes (count := count) (k := 1) (by omega) (by decide)
  refine enterSlice nipPart nipCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [frame, vecAt, first, last, Counts.span, Counts.distance, test, few,
    decide_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, frame, rfl, rfl,
    by spot_changes⟩

/-- The top header moves over the header below it. A block that was there
is released. -/
theorem nipMove {a0 b0 b1 b2 : Word} {c : Nat} (b : Body p m sp vec out (count + 2) cap)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (at_ : head = out + word (24 * count))
    (h0 : readLE m head 8 = a0) (h2 : readLE m (head + 16#64) 8 = a0 + word c)
    (h3 : readLE m (head + 24#64) 8 = b0) (h4 : readLE m (head + 32#64) 8 = b1)
    (h5 : readLE m (head + 40#64) 8 = b2) :
    CheckedArrives p ⟨evalEntry + 6914, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes ((head, 48) :: spots sp []) m heap ∧
      (readLE heap head 8 = b0 ∧ readLE heap (head + 8#64) 8 = b1 ∧
        readLE heap (head + 16#64) 8 = b2 ∧ readLE heap (head + 24#64) 8 = 0#64 ∧
        readLE heap (head + 32#64) 8 = 0#64 ∧ readLE heap (head + 40#64) 8 = 0#64) ∧
      if a0 = 0#64 then t.pc = evalEntry + 7018 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧
        t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧ t.regs 0 = head + 48#64 ∧ t.regs 2 = head + 24#64 ∧
        t.mem = heap
      else Calling sp fs r heap (HeapService.delete).base (evalEntry + 6999) t ∧
        t.regs 7 = a0 ∧ t.regs 6 = word c) := by
  obtain ⟨linked, room, vecAt, read, -, away, first, last, -, fits, small, rd, wr, far, -⟩ := b
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have test := fewBytes (count := count + 2) (k := 1) (by omega) (by decide)
  have ended := end_of (k := 2) at_
  have start := back_from (k := 2) at_
  simp only [show word (24 * 2) = 48#64 from rfl] at ended start
  have R := rd count 2 (by decide) fits
  have W := wr count 2 (by decide) fits
  rw [← at_] at R W
  have R0 : UserSpan p.readable head 8 := by simpa using R.field 0 8 (by decide)
  have R2 : UserSpan p.readable (head + 16#64) 8 := R.field 16 8 (by decide)
  have R3 : UserSpan p.readable (head + 24#64) 16 := R.field 24 16 (by decide)
  have R5 : UserSpan p.readable (head + 40#64) 8 := R.field 40 8 (by decide)
  have W0 : UserSpan p.writable head 16 := by simpa using W.field 0 16 (by decide)
  have W2 : UserSpan p.writable (head + 16#64) 8 := W.field 16 8 (by decide)
  have W3 : UserSpan p.writable (head + 24#64) 16 := W.field 24 16 (by decide)
  have W5 : UserSpan p.writable (head + 40#64) 8 := W.field 40 8 (by decide)
  refine enterSlice nipPart nipCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [frame, vecAt, first, last, Counts.span, Counts.distance, test,
    show ¬count + 2 ≤ 1 by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
  rw [ended]
  x86_steps 4 code ex room [start, h0, h2, h3, h4, h5]
  have built : Changes ((head, 48) :: spots sp []) m (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8
      (storeLE 8 (storeLE 8 m (head + 40#64) 0#64) (head + 24#64) 0#64) (head + 32#64) 0#64)
      (head + 16#64) b2) head b0) (head + 8#64) b1) := by move_changes
  have fields : ∀ heap, heap = (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m
      (head + 40#64) 0#64) (head + 24#64) 0#64) (head + 32#64) 0#64) (head + 16#64) b2) head b0)
      (head + 8#64) b1) → readLE heap head 8 = b0 ∧ readLE heap (head + 8#64) 8 = b1 ∧
        readLE heap (head + 16#64) 8 = b2 ∧ readLE heap (head + 24#64) 8 = 0#64 ∧
        readLE heap (head + 32#64) 8 = 0#64 ∧ readLE heap (head + 40#64) 8 = 0#64 := by
    rintro _ rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> x86_norm [BitVec.add_zero]
  by_cases none : a0 = 0#64
  · subst none
    x86_steps 1 code ex room [beq_self_eq_true, ↓reduceIte] 104
    exact ⟨by dsimp only; decide, _, .refl, _, built, fields _ rfl, by dsimp only; decide, rfl, top,
      frame, rfl, rfl, rfl, rfl⟩
  · have some' : (a0 == 0#64) = false := by simpa using none
    x86_steps 2 code ex room [some', Bool.false_eq_true, ↓reduceIte, top, spanBack]
    refine ⟨by dsimp only; decide, _, .refl, _, built, fields _ rfl, ?_⟩
    rw [ite_eq_right none]
    exact ⟨⟨by dsimp only [HeapService.base]; decide, rfl, by rw [linkSlot_eq]; rfl,
      by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl, rfl⟩

/-- The end of the stack moves back over the cleared header. -/
theorem nipEnd (b : Body p m sp vec out (count + 2) cap) (e : Exits p m sp err altHi altLo)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (at_ : head = out + word (24 * count))
    (a0 : r 0 = head + 48#64) (a2 : r 2 = head + 24#64)
    (h3 : readLE m (head + 24#64) 8 = 0#64) :
    CheckedArrives p ⟨evalEntry + 7018, r, f, m, fs⟩ (fun t =>
      Restacked fs sp (r 12) altHi altLo (count + 1) t ∧
      Changes ((vec + 8#64, 8) :: spots sp []) m t.mem ∧
      readLE t.mem (vec + 8#64) 8 = head + 24#64) := by
  have away := b.frameVec
  obtain ⟨linked, room, vecAt, read, write, -, first, last, -, fits, small, rd, wr, -, gap⟩ := b
  obtain ⟨-, -, -, alt, altEnd⟩ := e
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have w8 : UserSpan p.writable (vec + 8#64) 8 := write.field 8 8 (by decide)
  have R := rd count 2 (by decide) fits
  have G := gap count 2 (by decide) fits
  rw [← at_] at R G
  have R3 : UserSpan p.readable (head + 24#64) 8 := R.field 24 8 (by decide)
  refine enterSlice nipPart nipCode 104 linked rfl (by decide) fun code ex => ?_
  have number := headCount (k := 1) at_ (by omega)
  rw [show word (24 * 1) = 24#64 from rfl] at number
  x86_steps 3 code ex room [frame, a0, a2, vecAt, first, h3, alt, altEnd, StackReads.beyond away,
    BitVec.sub_eq_add_neg, number, beq_self_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, ⟨⟨by dsimp only; decide, top, frame, rfl, rfl⟩, rfl, rfl,
    rfl⟩, by move_changes, StackReads.eight _ _ _⟩

/-- After the release the header of the stack is read again. -/
theorem nipBack (b : Body p m sp vec out (count + 2) cap) (e : Exits p m sp err altHi altLo)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (at_ : head = out + word (24 * count))
    (h3 : readLE m (head + 24#64) 8 = 0#64) :
    CheckedArrives p ⟨evalEntry + 6999, r, f, m, fs⟩ (fun t =>
      Restacked fs sp (r 12) altHi altLo (count + 1) t ∧
      Changes ((vec + 8#64, 8) :: spots sp []) m t.mem ∧
      readLE t.mem (vec + 8#64) 8 = head + 24#64) := by
  have run (pc : Word) (at' : pc = evalEntry + 7018) (g : Nat → Word) (f : Flags)
      (g4 : g 4 = sp) (g5 : g 5 = sp + 1840#64) (g12 : g 12 = r 12) (g0 : g 0 = head + 48#64)
      (g2 : g 2 = head + 24#64) := g12 ▸ at' ▸ nipEnd (f := f) (fs := fs) b e g4 g5 at_ g0 g2 h3
  obtain ⟨linked, room, vecAt, read, write, -, first, last, -, fits, small, rd, wr, -, gap⟩ := b
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have ended := end_of (k := 2) at_
  have start := back_from (k := 2) at_
  simp only [show word (24 * 2) = 48#64 from rfl] at ended start
  have R := rd count 2 (by decide) fits
  rw [← at_] at R
  have R5 : UserSpan p.readable (head + 40#64) 8 := R.field 40 8 (by decide)
  refine enterSlice nipPart nipCode 85 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [frame, vecAt, last, ended, start] 104
  exact run _ (by decide) _ _ top frame rfl rfl rfl

end BtcLean.Impl.ISA.X86.Interpreter
