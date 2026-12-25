import BtcLean.Impl.ISA.RV64.CoreEvalBody
import BtcLean.Impl.ISA.RV64.CoreEvalDropCode
import BtcLean.Impl.ISA.RV64.CoreEvalSlice

/-!
  # Running the start of a stack opcode on RV64

  Every handler finds the size of the headers in bytes and compares it with
  the size that it needs. The tactic here runs the path for a missing
  element.

  Checked claims:
  * `rowFields`, `twoFields`, `threeFields` and `fourFields`: every field of
    one or more headers in a permitted range can be accessed.
  * `fromFront`, `fromBack` and `fromBackField`: the ways in which the code
    computes the address of a header from the size of the stack.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State storeLE put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

/-- With at most `few` elements the handler at `pc` fails with the status 17. -/
def FewCode (pc few : Nat) : Prop :=
  ∀ ⦃p : Permissions⦄ ⦃m : Memory⦄ ⦃E : EvalCall⦄ ⦃out : Word⦄ ⦃r : Nat → Word⦄
    ⦃count cap : Nat⦄, Body p m E out count cap → EvalHold E r → count ≤ few →
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 pc, r, m⟩
      (FailedAt r E.altLast E.altFirst (storeLE 4 m E.err 17))

/-- The registers at the size check of the loop with `count` elements. -/
def Recounted (E : EvalCall) (count : Nat) (t : State) : Prop :=
  EvalSite E (evalEntry + 484) t ∧ t.regs 25 = E.altLast ∧ t.regs 26 = E.altFirst ∧
    t.regs 20 = third ∧ t.regs 12 = word count

variable {permit : Word → Prop} {a out head : Word} {count k : Nat}

/-- The three fields of a header. -/
theorem rowFields (h : Span permit a 24) (even : a.toNat % 8 = 0) :
    DataAccess permit a 8 ∧ DataAccess permit (a + 8#64) 8 ∧ DataAccess permit (a + 16#64) 8 :=
  ⟨first_access h even 8 (by decide) (by decide),
    field_access h even 8#64 8 (by decide) (by decide),
    field_access h even 16#64 8 (by decide) (by decide)⟩

/-- The fields of two headers. -/
theorem twoFields (h : Span permit a 48) (even : a.toNat % 8 = 0) :
    (DataAccess permit a 8 ∧ DataAccess permit (a + 8#64) 8 ∧ DataAccess permit (a + 16#64) 8) ∧
      DataAccess permit (a + 24#64) 8 ∧ DataAccess permit (a + 32#64) 8 ∧
      DataAccess permit (a + 40#64) 8 :=
  ⟨rowFields (span_head h (by decide)) even, field_access h even 24#64 8 (by decide) (by decide),
    field_access h even 32#64 8 (by decide) (by decide),
    field_access h even 40#64 8 (by decide) (by decide)⟩

/-- The fields of three headers. -/
theorem threeFields (h : Span permit a 72) (even : a.toNat % 8 = 0) :
    ((DataAccess permit a 8 ∧ DataAccess permit (a + 8#64) 8 ∧
      DataAccess permit (a + 16#64) 8) ∧
      DataAccess permit (a + 24#64) 8 ∧ DataAccess permit (a + 32#64) 8 ∧
      DataAccess permit (a + 40#64) 8) ∧
      DataAccess permit (a + 48#64) 8 ∧ DataAccess permit (a + 56#64) 8 ∧
      DataAccess permit (a + 64#64) 8 :=
  ⟨twoFields (span_head h (by decide)) even, field_access h even 48#64 8 (by decide) (by decide),
    field_access h even 56#64 8 (by decide) (by decide),
    field_access h even 64#64 8 (by decide) (by decide)⟩

/-- The fields of four headers. -/
theorem fourFields (h : Span permit a 96) (even : a.toNat % 8 = 0) :
    (((DataAccess permit a 8 ∧ DataAccess permit (a + 8#64) 8 ∧
      DataAccess permit (a + 16#64) 8) ∧
      DataAccess permit (a + 24#64) 8 ∧ DataAccess permit (a + 32#64) 8 ∧
      DataAccess permit (a + 40#64) 8) ∧
      DataAccess permit (a + 48#64) 8 ∧ DataAccess permit (a + 56#64) 8 ∧
      DataAccess permit (a + 64#64) 8) ∧
      DataAccess permit (a + 72#64) 8 ∧ DataAccess permit (a + 80#64) 8 ∧
      DataAccess permit (a + 88#64) 8 :=
  ⟨threeFields (span_head h (by decide)) even, field_access h even 72#64 8 (by decide) (by decide),
    field_access h even 80#64 8 (by decide) (by decide),
    field_access h even 88#64 8 (by decide) (by decide)⟩

/-- The start of the outer block comes first in the sum. -/
theorem fromFront (k : Nat) (at_ : head = out + word (24 * count)) (x : Word) :
    out + (word (24 * (count + k)) + x) = head + (BitVec.ofNat 64 (24 * k) + x) := back_from at_ x

/-- It comes last. -/
theorem fromBack (k : Nat) (at_ : head = out + word (24 * count)) (x : Word) :
    word (24 * (count + k)) + (x + out) = head + (BitVec.ofNat 64 (24 * k) + x) := by
  rw [← BitVec.add_assoc, BitVec.add_comm _ out, back_from at_ x]

/-- The same with the offset of a field after it. -/
theorem fromBackField (k : Nat) (at_ : head = out + word (24 * count)) (x y : Word) :
    word (24 * (count + k)) + (x + (out + y)) = head + (BitVec.ofNat 64 (24 * k) + (x + y)) := by
  rw [← BitVec.add_assoc x, BitVec.add_comm x out, BitVec.add_assoc out, ← BitVec.add_assoc,
    BitVec.add_comm _ out, BitVec.add_assoc, back_from at_ (x + y)]

/-- Too few elements for a handler that needs more than `k`. The arguments are
the slices with the code of the test and with the code of the failure, and the
distance from the first slice to the constant for the number of headers. -/
macro "rv_few_code " k:num part:ident code:ident fail:ident fcode:ident far:num :
    tactic => `(tactic| (
  intro p m E out r count cap b hold few
  obtain ⟨r2, -, -, r9, -, r19, -⟩ := hold.all
  have room := b.room
  have first := b.first
  have last := b.last
  have alt := b.alt
  have altEnd := b.altEnd
  have ratio := b.ratio
  have ratioRead := b.ratioRead
  have errWrite := b.errWrite
  have v8 := field_access b.readVec b.evenVec 8#64 8 (by decide) (by decide)
  have v0 := first_access b.readVec b.evenVec 8 (by decide) (by decide)
  have test := fewBytes (count := count) (k := $k) (by decide) few
  have null : (E.err == 0#64) = false := by simpa using b.errSome
  have at_ : Slice.base $part + BitVec.ofNat 64 $far = thirdAt := by decide
  simp only [Nat.reduceMul, BitVec.reduceOfNat, BitVec.reduceToNat] at test at_
  refine enterSlice $part $code 0 b.linked rfl (by decide) fun code ex => ?_
  rv_steps 2 code ex room [r2, r9, first, last, at_, ratio, X86.Counts.span,
    X86.Counts.distance, test]
  refine enterSlice $fail $fcode 0 b.linked rfl (by decide) fun code ex => ?_
  rv_steps 3 code ex room [r2, alt, altEnd, r19, null]
  exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply], rfl, rfl, rfl, rfl⟩))

end BtcLean.Impl.ISA.RV64.CoreEval
