import BtcLean.Impl.ISA.X86.InterpreterMoveSite
import BtcLean.Impl.ISA.X86.InterpreterPickEnterCode

/-!
  # The place of the element for OP_PICK and OP_ROLL on x86-64

  After the removal of the operand the code compares the number with zero and
  with the count of the elements. It then computes the address of the header.

  Checked claims:
  * `pickBad`: both failed tests lead to the exit for a missing operand.
  * `pickFind`: otherwise R13 has the address of the right header.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

private def testRaw := isa_region coreAMD64EvalScript 3251 77
private def testCode := testRaw.val
private def testPart : Slice := ⟨3251, testCode, _, by decide +kernel, testRaw.property⟩

private def findRaw := isa_region coreAMD64EvalScript 12939 20
private def findCode := findRaw.val
private def findPart : Slice := ⟨12939, findCode, _, by decide +kernel, findRaw.property⟩

variable {p : Permissions} {m : Memory} {fs sp vec out : Word} {r : Nat → Word} {f : Flags}
  {count cap i : Nat} {v : Int}

/-- A small natural number stays the same. -/
theorem pickIndex_nat (small : i < 2 ^ 32) : pickIndex i = word i := by
  rw [pickIndex, BitVec.ofInt_natCast]
  exact Counts.low small

/-- The sign of the register is the sign of the number. -/
theorem pickIndex_sign (small : v.natAbs < 2 ^ 31) :
    ((pickIndex v).truncate 32).toInt = v := by
  have wide : BitVec.truncate 32 (pickIndex v) = BitVec.truncate 32 (BitVec.ofInt 64 v) := by
    ext i lt
    simp [pickIndex, show i < 64 by omega]
  rw [wide, BitVec.truncate_eq_setWidth, BitVec.toInt_setWidth, BitVec.toNat_ofInt]
  simp only [Int.bmod]
  omega

/-- The value of a small count in 32 bits. -/
theorem lowInt (small : i < 2 ^ 31) : ((word i).truncate 32).toInt = i := by
  rw [← pickIndex_nat (by omega)]
  exact pickIndex_sign (by simpa using small)

/-- The complement of an index counts from the end. -/
theorem pickFlip (small : i < 2 ^ 31) : BitVec.signExtend 64 (BitVec.truncate 32
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (~~~word i)))) = -word (i + 1) := by
  have value : (word i).toNat = i := Counts.value (by omega)
  have narrow : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (~~~word i))) =
      ~~~(BitVec.truncate 32 (word i)) := by
    ext i lt
    simp
  have sign : (BitVec.truncate 32 (word i)).msb = false := by
    rw [BitVec.msb_eq_decide]
    simp
    omega
  rw [narrow, BitVec.signExtend_not (by decide), BitVec.signExtend_eq_setWidth_of_msb_false sign,
    ← Counts.add, BitVec.neg_add]
  have := Counts.low (n := i) (by omega)
  change ~~~(BitVec.zeroExtend 64 (BitVec.truncate 32 (word i))) = _
  rw [this, BitVec.not_eq_neg_add]

/-- A number out of range leads to the error exit. -/
theorem pickBad (b : Body p m sp vec out (count + 1) cap)
    (frame : r 5 = sp + 1840#64) (index : r 3 = pickIndex v) (small : v.natAbs < 2 ^ 31)
    (bad : v < 0 ∨ (count : Int) < v) :
    CheckedArrives p ⟨evalEntry + 3251, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 11261 ∧ t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧
      t.regs 12 = r 12 ∧ t.fsBase = fs ∧ Changes (spots sp [(56#64, 8)]) m t.mem) := by
  have value := pickIndex_sign small
  obtain ⟨linked, room, vecAt, read, -, away, first, last, -, fits, few, -, -, -, -⟩ := b
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have total := lowInt (i := count + 1) (by omega)
  refine enterSlice testPart testCode 0 linked rfl (by decide) fun code ex => ?_
  by_cases below : v < 0
  · x86_steps 1 code ex room [index, value, below, decide_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl, rfl, .refl⟩
  · have beyond : (count : Int) < v := bad.resolve_left below
    x86_steps 3 code ex room [index, value, below, decide_false, Bool.false_eq_true, ↓reduceIte,
      frame, vecAt, first, last, spanBack, Multi.quotient (n := count + 1) (by omega), total,
      show ((count + 1 : ℕ) : Int) ≤ v by omega, decide_true]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, frame, rfl, rfl,
      by spot_changes⟩

/-- The header of the element. -/
theorem pickFind (b : Body p m sp vec out (count + 1) cap) (top : r 4 = sp)
    (frame : r 5 = sp + 1840#64) (index : r 3 = word i) (small : i ≤ count) :
    CheckedArrives p ⟨evalEntry + 3251, r, f, m, fs⟩ (fun t => ∃ g heap,
      g 5 = r 5 ∧ g 12 = r 12 ∧ Changes (spots sp [(56#64, 8)]) m heap ∧
      Reached fs sp g 12951 heap t ∧ t.regs 13 = out + word (24 * (count - i)) ∧
      t.regs 3 = word i ∧ t.regs 16 = 0#64 ∧ t.regs 17 = 0#64) := by
  obtain ⟨linked, room, vecAt, read, -, away, first, last, -, fits, few, -, -, -, -⟩ := b
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have total := lowInt (i := count + 1) (by omega)
  have value := lowInt (i := i) (by omega)
  have flip := pickFlip (i := i) (by omega)
  have found := Multi.fromEnd (n := count + 1) (k := i + 1) (by omega)
  have carry := Multi.inRange (n := count + 1) (k := i + 1) (by omega) (by omega) (by omega)
  rw [show count + 1 - (i + 1) = count - i by omega] at found carry
  have further (x : Word) : -word (i + 1) + (word (count + 1) + x) = word (count - i) + x := by
    rw [← BitVec.add_assoc, found]
  refine enterSlice testPart testCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 4 code ex room [index, value, show ¬(i : Int) < 0 by omega, frame, vecAt, first, last,
    spanBack, Multi.quotient (n := count + 1) (by omega), total,
    show ¬((count + 1 : ℕ) : Int) ≤ i by omega, Counts.low (n := i) (by omega), flip, found, carry,
    decide_false, Bool.false_eq_true, ↓reduceIte]
  refine enterSlice findPart findCode 0 (linked.write (room.store 56#64 8 (by decide))) rfl
    (by decide) fun code ex => ?_
  x86_steps 1 code ex room [BitVec.zero_add, BitVec.add_zero, further,
    headerBytes (count - i)] 12
  exact ⟨by dsimp only; decide, _, .refl, put r 13 (out + word (24 * (count - i))), _,
    by simp [put_apply, frame], by simp [put_apply], by spot_changes,
    ⟨by dsimp only; decide, rfl, top, by same_regs [frame], rfl⟩, by simp [put_apply],
    by simp [put_apply, index], by simp [put_apply], by simp [put_apply]⟩

end BtcLean.Impl.ISA.X86.Interpreter
