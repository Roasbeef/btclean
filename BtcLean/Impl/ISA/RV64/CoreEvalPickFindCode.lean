import BtcLean.Impl.ISA.RV64.CoreEvalMultiCounts
import BtcLean.Impl.ISA.RV64.CoreEvalPickEnterCode

/-!
  # The place of the element for OP_PICK and OP_ROLL on RV64

  After the removal of the operand the code compares the number with zero and
  with the count of the elements. It then computes the address of the header.

  Checked claims:
  * `pickBad`: both failed tests end the call with the status 17.
  * `pickFind`: otherwise X8 has the address of the right header.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

set_option maxRecDepth 65536

private def testRaw := isa_region coreRV64EvalScript 2444 60
private def failRaw := isa_region coreRV64EvalScript 13858 26
private def placeRaw := isa_region coreRV64EvalScript 8628 14

private def testCode := testRaw.val
private def failCode := failRaw.val
private def placeCode := placeRaw.val

private def testSlice : Slice := ⟨2444, testCode, by decide +kernel, _, by decide +kernel,
  testRaw.property⟩
private def failSlice : Slice := ⟨13858, failCode, by decide +kernel, _, by decide +kernel,
  failRaw.property⟩
private def placeSlice : Slice := ⟨8628, placeCode, by decide +kernel, _, by decide +kernel,
  placeRaw.property⟩

variable {p : Permissions} {m : Memory} {E : EvalCall} {out : Word} {r : Nat → Word}
  {count cap i : Nat} {v : Int}

/-- A count as a 32-bit number. -/
theorem lowCount (small : i < 2 ^ 31) : ((word i).truncate 32).signExtend 64 = word i :=
  X86.Counts.signed small

/-- The complement of an index counts from the end. -/
theorem pickFlip (small : i < 2 ^ 31) :
    word i ^^^ 18446744073709551615#64 = BitVec.ofNat 64 (2 ^ 64 - (i + 1)) := by
  have all : (18446744073709551615#64 : Word) = BitVec.allOnes 64 := by decide
  rw [all, BitVec.xor_allOnes]
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_not, X86.Counts.value (by omega), BitVec.toNat_ofNat]
  omega

/-- The failure of a test of the number. -/
private theorem pickFails (b : Body p m E out count cap) (hold : EvalHold E r) :
    CheckedArrives p ⟨evalEntry + 13858#64, r, m⟩
      (FailedAt r E.altLast E.altFirst (storeLE 4 m E.err 17)) := by
  obtain ⟨r2, -, -, -, -, r19, -⟩ := hold.all
  have room := b.room
  have alt := b.alt
  have altEnd := b.altEnd
  have errWrite := b.errWrite
  have null : (E.err == 0#64) = false := by simpa using b.errSome
  refine enterSlice failSlice failCode 0 b.linked rfl (by decide) fun code ex => ?_
  rv_steps 3 code ex room [r2, alt, altEnd, r19, null, bne]
  exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply], rfl, rfl, rfl, rfl⟩

/-- A number out of range ends the call. -/
theorem pickBad (b : Body p m E out (count + 1) cap) (hold : EvalHold E r)
    (index : r 26 = BitVec.ofInt 64 v) (small : v.natAbs < 2 ^ 31)
    (bad : v < 0 ∨ (count : Int) < v) :
    CheckedArrives p ⟨evalEntry + 2444#64, r, m⟩
      (FailedAt r E.altLast E.altFirst (storeLE 4 m E.err 17)) := by
  have value := pickIndex_int small
  obtain ⟨r2, -, -, r9, -⟩ := hold.all
  have room := b.room
  have first := b.first
  have last := b.last
  have fits := b.fits
  have few := b.small
  have ratio := b.ratio
  have ratioRead := b.ratioRead
  have v8 := field_access b.readVec b.evenVec 8#64 8 (by decide) (by decide)
  have v0 := first_access b.readVec b.evenVec 8 (by decide) (by decide)
  have zero : (0#64 : Word).toInt = 0 := by decide
  have at_ : testSlice.base + 2796268#64 = thirdAt := by decide
  have finish : ∀ q : Nat → Word, (∀ j ∈ evalKept, q j = r j) →
      CheckedArrives p ⟨evalEntry + 13858#64, q, m⟩
        (FailedAt r E.altLast E.altFirst (storeLE 4 m E.err 17)) := by
    intro q same
    obtain ⟨t, path, pc, kept, rest⟩ := pickFails b (hold.keep same)
    exact ⟨t, path, pc, fun j mem => (kept j mem).trans (same j (by
      revert j
      decide)), rest⟩
  refine enterSlice testSlice testCode 0 b.linked rfl (by decide) fun code ex => ?_
  by_cases below : v < 0
  · have no : (0 ≤ v) = False := by simpa using below
    rv_steps 2 code ex room [index, value, zero, no]
    exact finish _ fun _ _ => rfl
  · have beyond : (count : Int) < v := bad.resolve_left below
    have yes : (0 ≤ v) = True := by simpa using below
    have total : (word (count + 1)).toInt = ((count + 1 : ℕ) : Int) := word_int (by omega)
    have over : (v < ((count + 1 : ℕ) : Int)) = False := by
      simp only [eq_iff_iff, iff_false]
      omega
    rv_steps 3 code ex room [index, value, zero, yes, r9, first, last, at_, ratio,
      X86.Counts.span, X86.Counts.distance, elementCount (count := count + 1) (by omega),
      lowCount (i := count + 1) (by omega), total, over]
    exact finish _ (by simp [evalKept, put_apply])

/-- The header of the element. -/
theorem pickFind (b : Body p m E out (count + 1) cap) (hold : EvalHold E r)
    (index : r 26 = word i) (le : i ≤ count) :
    CheckedArrives p ⟨evalEntry + 2444#64, r, m⟩ fun t => t.mem = m ∧
      Reach E 8638 [(8, out + word (24 * (count - i))), (26, word i), (20, third)] t := by
  obtain ⟨r2, -, -, r9, -⟩ := hold.all
  have room := b.room
  have first := b.first
  have last := b.last
  have fits := b.fits
  have few := b.small
  have ratio := b.ratio
  have ratioRead := b.ratioRead
  have v8 := field_access b.readVec b.evenVec 8#64 8 (by decide) (by decide)
  have v0 := first_access b.readVec b.evenVec 8 (by decide) (by decide)
  have at_ : testSlice.base + 2796268#64 = thirdAt := by decide
  have plus := signedNonneg (n := i) (by omega)
  have under : ((word i).toInt < (word (count + 1)).toInt) = True := by
    rw [show word (count + 1) = BitVec.ofNat 64 (count + 1) from rfl,
      signedUnder (by omega) (by omega)]
    exact eq_true (by omega)
  have flip := pickFlip (i := i) (by omega)
  have found : BitVec.ofNat 64 (2 ^ 64 - (i + 1)) + word (count + 1) = word (count - i) := by
    refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_add, X86.Counts.value (by omega), X86.Counts.value (by omega),
      BitVec.toNat_ofNat]
    omega
  have carry : ¬(BitVec.ofNat 64 (2 ^ 64 - (i + 1)) : Word).toNat ≤ (word (count - i)).toNat := by
    rw [X86.Counts.value (by omega), BitVec.toNat_ofNat]
    omega
  refine enterSlice testSlice testCode 0 b.linked rfl (by decide) fun code ex => ?_
  rv_steps 4 code ex room [index, plus, under, r9, first, last, at_, ratio,
    X86.Counts.span, X86.Counts.distance, elementCount (count := count + 1) (by omega),
    lowCount (i := count + 1) (by omega), flip, found, carry]
  refine enterSlice placeSlice placeCode 0 b.linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [Multi.headerOffset, BitVec.add_comm _ out] 10
  refine ⟨_, .refl, rfl, ⟨by dsimp only; decide, hold.keep (by simp [evalKept, put_apply])⟩, ?_⟩
  simp [Regs, put_apply, index]

end BtcLean.Impl.ISA.RV64.CoreEval
