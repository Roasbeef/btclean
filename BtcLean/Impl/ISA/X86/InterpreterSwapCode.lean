import BtcLean.Impl.ISA.X86.InterpreterBody
import BtcLean.Impl.ISA.X86.InterpreterExits
import BtcLean.Impl.ISA.X86.InterpreterRestacked

/-!
  # The code of OP_SWAP on x86-64

  OP_SWAP exchanges the headers of the top two elements in vector registers
  and makes no call.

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

private def swapRaw := isa_region coreAMD64EvalScript 7399 127
private def swapCode := swapRaw.val
private def swapPart : Slice := ⟨7399, swapCode, _, by decide +kernel, swapRaw.property⟩

/-- OP_SWAP finds fewer than two elements. -/
theorem swapFew (b : Body p m sp vec out count cap) (frame : r 5 = sp + 1840#64)
    (few : count ≤ 1) :
    CheckedArrives p ⟨evalEntry + 7399, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 11459 ∧ t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧
      t.fsBase = fs ∧ Changes (spots sp [(56#64, 8)]) m t.mem) := by
  obtain ⟨linked, room, vecAt, read, -, away, first, last, -, fits, small, -, -, -, -⟩ := b
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have test := fewBytes (count := count) (k := 1) (by omega) (by decide)
  refine enterSlice swapPart swapCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 2 code ex room [frame, vecAt, first, last, Counts.span, Counts.distance, test, few,
    decide_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, frame, rfl, rfl,
    by spot_changes⟩

/-- OP_SWAP exchanges the top two headers. -/
theorem swapMove {a0 a1 a2 b0 b1 b2 : Word} (b : Body p m sp vec out (count + 2) cap)
    (e : Exits p m sp err altHi altLo) (top : r 4 = sp)
    (frame : r 5 = sp + 1840#64) (at_ : head = out + word (24 * count))
    (h0 : readLE m head 8 = a0) (h1 : readLE m (head + 8#64) 8 = a1)
    (h2 : readLE m (head + 16#64) 8 = a2) (h3 : readLE m (head + 24#64) 8 = b0)
    (h4 : readLE m (head + 32#64) 8 = b1) (h5 : readLE m (head + 40#64) 8 = b2) :
    CheckedArrives p ⟨evalEntry + 7399, r, f, m, fs⟩ (fun t =>
      Restacked fs sp (r 12) altHi altLo (count + 2) t ∧
      Changes ((head, 48) :: spots sp [(56#64, 8)]) m t.mem ∧
      readLE t.mem head 8 = b0 ∧ readLE t.mem (head + 8#64) 8 = b1 ∧
      readLE t.mem (head + 16#64) 8 = b2 ∧ readLE t.mem (head + 24#64) 8 = a0 ∧
      readLE t.mem (head + 32#64) 8 = a1 ∧ readLE t.mem (head + 40#64) 8 = a2) := by
  obtain ⟨linked, room, vecAt, read, -, away, first, last, -, fits, small, rd, wr, far, -⟩ := b
  obtain ⟨-, -, -, alt, altEnd⟩ := e
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have test := fewBytes (count := count + 2) (k := 1) (by omega) (by decide)
  have ended := end_of (k := 2) at_
  have start := back_from (k := 2) at_
  simp only [show word (24 * 2) = 48#64 from rfl] at ended start
  have R := rd count 2 (by decide) fits
  have W := wr count 2 (by decide) fits
  have F := far count 2 (by decide) fits
  rw [← at_] at R W F
  have R0 : UserSpan p.readable head 16 := by simpa using R.field 0 16 (by decide)
  have R1 : UserSpan p.readable (head + 16#64) 16 := R.field 16 16 (by decide)
  have R2 : UserSpan p.readable (head + 32#64) 16 := R.field 32 16 (by decide)
  have W0 : UserSpan p.writable head 16 := by simpa using W.field 0 16 (by decide)
  have W1 : UserSpan p.writable (head + 16#64) 16 := W.field 16 16 (by decide)
  have W2 : UserSpan p.writable (head + 32#64) 16 := W.field 32 16 (by decide)
  refine enterSlice swapPart swapCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 2 code ex room [frame, vecAt, first, last, Counts.span, Counts.distance, test,
    show ¬count + 2 ≤ 1 by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
  rw [ended] at code ⊢
  x86_steps 4 code ex room [frame, alt, altEnd, start, foreignField F, foreignFirst F,
    h0, h1, h2, h3, h4, h5]
  refine ⟨by dsimp only; decide, _, .refl, ⟨⟨by dsimp only; decide, top, frame, rfl, rfl⟩, rfl, rfl,
    elementCount (by omega)⟩, by move_changes, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    x86_norm [foreignField F, foreignFirst F]

end BtcLean.Impl.ISA.X86.Interpreter
