import BtcLean.Impl.ISA.X86.InterpreterBody
import BtcLean.Impl.ISA.X86.InterpreterExits
import BtcLean.Impl.ISA.X86.InterpreterRestacked

/-!
  # The code of OP_ROT on x86-64

  OP_ROT moves the third element to the top. The code permutes the three
  headers in registers and makes no call.

  Checked claims:
  * Too few elements lead to the exit for a missing operand.
  * Otherwise the headers are in the new order, and the handler reaches the
    size check.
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

private def rotRaw := isa_region coreAMD64EvalScript 7203 74
private def rotCode := rotRaw.val
private def rotPart : Slice := ⟨7203, rotCode, _, by decide +kernel, rotRaw.property⟩
private def moveRaw := isa_region coreAMD64EvalScript 17514 121
private def moveCode := moveRaw.val
private def movePart : Slice := ⟨17514, moveCode, _, by decide +kernel, moveRaw.property⟩

/-- OP_ROT finds fewer than three elements. -/
theorem rotFew (b : Body p m sp vec out count cap) (frame : r 5 = sp + 1840#64)
    (few : count ≤ 2) :
    CheckedArrives p ⟨evalEntry + 7203, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 11503 ∧ t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧
      t.fsBase = fs ∧ Changes (spots sp [(56#64, 8)]) m t.mem) := by
  obtain ⟨linked, room, vecAt, read, -, away, first, last, -, fits, small, -, -, -, -⟩ := b
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have test := fewBytes (count := count) (k := 2) (by omega) (by decide)
  refine enterSlice rotPart rotCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 2 code ex room [frame, vecAt, first, last, Counts.span, Counts.distance, test, few,
    decide_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, frame, rfl, rfl,
    by spot_changes⟩

/-- OP_ROT permutes the top three headers. -/
theorem rotMove {a0 a1 a2 b0 b1 b2 c0 c1 c2 : Word} (b : Body p m sp vec out (count + 3) cap)
    (e : Exits p m sp err altHi altLo) (top : r 4 = sp)
    (frame : r 5 = sp + 1840#64) (at_ : head = out + word (24 * count))
    (h0 : readLE m head 8 = a0) (h1 : readLE m (head + 8#64) 8 = a1)
    (h2 : readLE m (head + 16#64) 8 = a2) (h3 : readLE m (head + 24#64) 8 = b0)
    (h4 : readLE m (head + 32#64) 8 = b1) (h5 : readLE m (head + 40#64) 8 = b2)
    (h6 : readLE m (head + 48#64) 8 = c0) (h7 : readLE m (head + 56#64) 8 = c1)
    (h8 : readLE m (head + 64#64) 8 = c2) :
    CheckedArrives p ⟨evalEntry + 7203, r, f, m, fs⟩ (fun t =>
      Restacked fs sp (r 12) altHi altLo (count + 3) t ∧
      Changes ((head, 72) :: spots sp [(56#64, 8)]) m t.mem ∧
      readLE t.mem head 8 = b0 ∧ readLE t.mem (head + 8#64) 8 = b1 ∧
      readLE t.mem (head + 16#64) 8 = b2 ∧ readLE t.mem (head + 24#64) 8 = c0 ∧
      readLE t.mem (head + 32#64) 8 = c1 ∧ readLE t.mem (head + 40#64) 8 = c2 ∧
      readLE t.mem (head + 48#64) 8 = a0 ∧ readLE t.mem (head + 56#64) 8 = a1 ∧
      readLE t.mem (head + 64#64) 8 = a2) := by
  obtain ⟨linked, room, vecAt, read, -, away, first, last, -, fits, small, rd, wr, far, -⟩ := b
  obtain ⟨-, -, -, alt, altEnd⟩ := e
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have test := fewBytes (count := count + 3) (k := 2) (by omega) (by decide)
  have ended := end_of (k := 3) at_
  have start := back_from (k := 3) at_
  simp only [show word (24 * 3) = 72#64 from rfl] at ended start
  have R := rd count 3 (by decide) fits
  have W := wr count 3 (by decide) fits
  have F := far count 3 (by decide) fits
  rw [← at_] at R W F
  have R0 : UserSpan p.readable head 16 := by simpa using R.field 0 16 (by decide)
  have R1 : UserSpan p.readable (head + 16#64) 16 := R.field 16 16 (by decide)
  have R2 : UserSpan p.readable (head + 32#64) 16 := R.field 32 16 (by decide)
  have R3 : UserSpan p.readable (head + 48#64) 8 := R.field 48 8 (by decide)
  have R4 : UserSpan p.readable (head + 56#64) 8 := R.field 56 8 (by decide)
  have R5 : UserSpan p.readable (head + 64#64) 8 := R.field 64 8 (by decide)
  have W0 : UserSpan p.writable head 16 := by simpa using W.field 0 16 (by decide)
  have W1 : UserSpan p.writable (head + 16#64) 16 := W.field 16 16 (by decide)
  have W2 : UserSpan p.writable (head + 32#64) 16 := W.field 32 16 (by decide)
  have V0 : UserSpan p.writable (head + 24#64) 8 := W.field 24 8 (by decide)
  have V1 : UserSpan p.writable (head + 32#64) 8 := W.field 32 8 (by decide)
  have V2 : UserSpan p.writable (head + 40#64) 8 := W.field 40 8 (by decide)
  have V3 : UserSpan p.writable (head + 48#64) 8 := W.field 48 8 (by decide)
  have V4 : UserSpan p.writable (head + 56#64) 8 := W.field 56 8 (by decide)
  have V5 : UserSpan p.writable (head + 64#64) 8 := W.field 64 8 (by decide)
  have number := elementCount (count := count + 3) (by omega)
  have carry := indexInside (count := count + 3) (j := 2) (by omega) (by decide) (by omega)
  rw [show 0#64 - word 2 = 18446744073709551614#64 from rfl] at carry
  refine enterSlice rotPart rotCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex room [frame, vecAt, first, last, Counts.span, Counts.distance, test, number,
    carry, show ¬count + 3 ≤ 2 by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
  rw [ended]
  refine enterSlice movePart moveCode 0 (linked.write (room.store 56#64 8 (by decide))) rfl
    (by decide) fun code ex => ?_
  x86_steps 10 code ex room [frame, alt, altEnd, start, foreignField F, foreignFirst F,
    h0, h1, h2, h3, h4, h5, h6, h7, h8]
  refine ⟨by dsimp only; decide, _, .refl, ⟨⟨by dsimp only; decide, top, frame, rfl, rfl⟩, rfl, rfl,
    rfl⟩, by move_changes, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    x86_norm [foreignField F, foreignFirst F]

end BtcLean.Impl.ISA.X86.Interpreter
