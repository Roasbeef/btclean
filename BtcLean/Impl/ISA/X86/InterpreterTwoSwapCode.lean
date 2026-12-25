import BtcLean.Impl.ISA.X86.InterpreterBody
import BtcLean.Impl.ISA.X86.InterpreterExits
import BtcLean.Impl.ISA.X86.InterpreterRestacked

/-!
  # The code of OP_2SWAP on x86-64

  OP_2SWAP exchanges the top two elements with the two below them. The code
  exchanges two pairs of headers in registers and makes no call.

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

private def twoSwapRaw := isa_region coreAMD64EvalScript 5392 77
private def twoSwapCode := twoSwapRaw.val
private def twoSwapPart : Slice := ⟨5392, twoSwapCode, _, by decide +kernel, twoSwapRaw.property⟩
private def testRaw := isa_region coreAMD64EvalScript 20766 18
private def testCode := testRaw.val
private def testPart : Slice := ⟨20766, testCode, _, by decide +kernel, testRaw.property⟩
private def moveRaw := isa_region coreAMD64EvalScript 23149 122
private def moveCode := moveRaw.val
private def movePart : Slice := ⟨23149, moveCode, _, by decide +kernel, moveRaw.property⟩

/-- OP_2SWAP finds fewer than four elements. -/
theorem twoSwapFew (b : Body p m sp vec out count cap) (frame : r 5 = sp + 1840#64)
    (few : count ≤ 3) :
    CheckedArrives p ⟨evalEntry + 5392, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 10198 ∧ t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧
      t.fsBase = fs ∧ Changes (spots sp [(56#64, 8)]) m t.mem) := by
  obtain ⟨linked, room, vecAt, read, -, away, first, last, -, fits, small, -, -, -, -⟩ := b
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have test := fewBytes (count := count) (k := 3) (by omega) (by decide)
  refine enterSlice twoSwapPart twoSwapCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 2 code ex room [frame, vecAt, first, last, Counts.span, Counts.distance, test, few,
    decide_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, frame, rfl, rfl,
    by spot_changes⟩

/-- OP_2SWAP exchanges two pairs of headers. -/
theorem twoSwapMove {a0 a1 a2 b0 b1 b2 c0 c1 c2 d0 d1 d2 : Word}
    (b : Body p m sp vec out (count + 4) cap) (e : Exits p m sp err altHi altLo) (top : r 4 = sp)
    (frame : r 5 = sp + 1840#64) (at_ : head = out + word (24 * count))
    (h0 : readLE m head 8 = a0)
    (h1 : readLE m (head + 8#64) 8 = a1)
    (h2 : readLE m (head + 16#64) 8 = a2)
    (h3 : readLE m (head + 24#64) 8 = b0)
    (h4 : readLE m (head + 32#64) 8 = b1)
    (h5 : readLE m (head + 40#64) 8 = b2)
    (h6 : readLE m (head + 48#64) 8 = c0)
    (h7 : readLE m (head + 56#64) 8 = c1)
    (h8 : readLE m (head + 64#64) 8 = c2)
    (h9 : readLE m (head + 72#64) 8 = d0)
    (h10 : readLE m (head + 80#64) 8 = d1)
    (h11 : readLE m (head + 88#64) 8 = d2) :
    CheckedArrives p ⟨evalEntry + 5392, r, f, m, fs⟩ (fun t =>
      Restacked fs sp (r 12) altHi altLo (count + 4) t ∧
      Changes ((head, 96) :: spots sp [(56#64, 8)]) m t.mem ∧
      readLE t.mem head 8 = c0 ∧
      readLE t.mem (head + 8#64) 8 = c1 ∧
      readLE t.mem (head + 16#64) 8 = c2 ∧
      readLE t.mem (head + 24#64) 8 = d0 ∧
      readLE t.mem (head + 32#64) 8 = d1 ∧
      readLE t.mem (head + 40#64) 8 = d2 ∧
      readLE t.mem (head + 48#64) 8 = a0 ∧
      readLE t.mem (head + 56#64) 8 = a1 ∧
      readLE t.mem (head + 64#64) 8 = a2 ∧
      readLE t.mem (head + 72#64) 8 = b0 ∧
      readLE t.mem (head + 80#64) 8 = b1 ∧
      readLE t.mem (head + 88#64) 8 = b2) := by
  obtain ⟨linked, room, vecAt, read, -, away, first, last, -, fits, small, rd, wr, far, -⟩ := b
  obtain ⟨-, -, -, alt, altEnd⟩ := e
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have test := fewBytes (count := count + 4) (k := 3) (by omega) (by decide)
  have ended := end_of (k := 4) at_
  have start := back_from (k := 4) at_
  simp only [show word (24 * 4) = 96#64 from rfl] at ended start
  have R := rd count 4 (by decide) fits
  have W := wr count 4 (by decide) fits
  have F := far count 4 (by decide) fits
  rw [← at_] at R W F
  have R0 : UserSpan p.readable head 8 := by simpa using R.field 0 8 (by decide)
  have R1 : UserSpan p.readable (head + 8#64) 8 := R.field 8 8 (by decide)
  have R2 : UserSpan p.readable (head + 16#64) 8 := R.field 16 8 (by decide)
  have R3 : UserSpan p.readable (head + 24#64) 8 := R.field 24 8 (by decide)
  have R4 : UserSpan p.readable (head + 32#64) 8 := R.field 32 8 (by decide)
  have R5 : UserSpan p.readable (head + 40#64) 8 := R.field 40 8 (by decide)
  have R6 : UserSpan p.readable (head + 48#64) 8 := R.field 48 8 (by decide)
  have R7 : UserSpan p.readable (head + 56#64) 8 := R.field 56 8 (by decide)
  have R8 : UserSpan p.readable (head + 64#64) 8 := R.field 64 8 (by decide)
  have R9 : UserSpan p.readable (head + 72#64) 8 := R.field 72 8 (by decide)
  have R10 : UserSpan p.readable (head + 80#64) 8 := R.field 80 8 (by decide)
  have R11 : UserSpan p.readable (head + 88#64) 8 := R.field 88 8 (by decide)
  have W0 : UserSpan p.writable head 8 := by simpa using W.field 0 8 (by decide)
  have W1 : UserSpan p.writable (head + 8#64) 8 := W.field 8 8 (by decide)
  have W2 : UserSpan p.writable (head + 16#64) 8 := W.field 16 8 (by decide)
  have W3 : UserSpan p.writable (head + 24#64) 8 := W.field 24 8 (by decide)
  have W4 : UserSpan p.writable (head + 32#64) 8 := W.field 32 8 (by decide)
  have W5 : UserSpan p.writable (head + 40#64) 8 := W.field 40 8 (by decide)
  have W6 : UserSpan p.writable (head + 48#64) 8 := W.field 48 8 (by decide)
  have W7 : UserSpan p.writable (head + 56#64) 8 := W.field 56 8 (by decide)
  have W8 : UserSpan p.writable (head + 64#64) 8 := W.field 64 8 (by decide)
  have W9 : UserSpan p.writable (head + 72#64) 8 := W.field 72 8 (by decide)
  have W10 : UserSpan p.writable (head + 80#64) 8 := W.field 80 8 (by decide)
  have W11 : UserSpan p.writable (head + 88#64) 8 := W.field 88 8 (by decide)
  have number := elementCount (count := count + 4) (by omega)
  have carry2 := indexInside (count := count + 4) (j := 2) (by omega) (by decide) (by omega)
  have carry4 := indexInside (count := count + 4) (j := 4) (by omega) (by decide) (by omega)
  rw [show 0#64 - word 2 = 18446744073709551614#64 from rfl] at carry2
  rw [show 0#64 - word 4 = 18446744073709551612#64 from rfl] at carry4
  refine enterSlice twoSwapPart twoSwapCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex room [frame, vecAt, first, last, Counts.span, Counts.distance, test, number,
    carry2, show ¬count + 4 ≤ 3 by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
  rw [ended]
  have linked := linked.write (v := head + 96#64) (room.store 56#64 8 (by decide))
  refine enterSlice testPart testCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [carry4, ↓reduceIte]
  refine enterSlice movePart moveCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 13 code ex room [frame, alt, altEnd, start, foreignField F, foreignFirst F,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  refine ⟨by dsimp only; decide, _, .refl, ⟨⟨by dsimp only; decide, top, frame, rfl, rfl⟩, rfl, rfl,
    rfl⟩, by move_changes, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    x86_norm [foreignField F, foreignFirst F]

end BtcLean.Impl.ISA.X86.Interpreter
