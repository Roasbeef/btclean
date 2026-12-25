import BtcLean.Impl.ISA.RV64.CoreEvalMoveSteps

/-!
  # The code of OP_ROT on RV64

  Checked claims:
  * `rotFew`: with fewer than three elements the handler fails.
  * `rotMove`: otherwise it writes the headers in the new order.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

set_option maxRecDepth 65536

private def rotRaw := isa_region coreRV64EvalScript 3960 42
private def rotBodyRaw := isa_region coreRV64EvalScript 7226 84
private def rotFailRaw := isa_region coreRV64EvalScript 14486 20

private def rotCode := rotRaw.val
private def rotBodyCode := rotBodyRaw.val
private def rotFailCode := rotFailRaw.val

private def rotSlice : Slice := ⟨3960, rotCode, by decide +kernel, _, by decide +kernel,
  rotRaw.property⟩
private def rotBodySlice : Slice := ⟨7226, rotBodyCode, by decide +kernel, _,
  by decide +kernel, rotBodyRaw.property⟩
private def rotFailSlice : Slice := ⟨14486, rotFailCode, by decide +kernel, _,
  by decide +kernel, rotFailRaw.property⟩

variable {p : Permissions} {m : Memory} {E : EvalCall} {out head : Word}
  {r : Nat → Word} {count cap : Nat}

/-- OP_ROT finds too few elements. -/
theorem rotFew : FewCode 3960 2 := by
  rv_few_code 2 rotSlice rotCode rotFailSlice rotFailCode 2794752

/-- OP_ROT moves the third header to the top. -/
theorem rotMove {a0 a1 a2 b0 b1 b2 c0 c1 c2 : Word}
    (b : Body p m E out (count + 3) cap)
    (hold : EvalHold E r) (at_ : head = out + word (24 * count))
    (h0 : readLE m head 8 = a0) (h1 : readLE m (head + 8#64) 8 = a1)
    (h2 : readLE m (head + 16#64) 8 = a2) (h3 : readLE m (head + 24#64) 8 = b0)
    (h4 : readLE m (head + 32#64) 8 = b1) (h5 : readLE m (head + 40#64) 8 = b2)
    (h6 : readLE m (head + 48#64) 8 = c0) (h7 : readLE m (head + 56#64) 8 = c1)
    (h8 : readLE m (head + 64#64) 8 = c2) :
    CheckedArrives p ⟨evalEntry + 3960, r, m⟩ (fun t => Recounted E (count + 3) t ∧
      Changes [(head, 72)] m t.mem ∧
      readLE t.mem head 8 = b0 ∧ readLE t.mem (head + 8#64) 8 = b1 ∧
      readLE t.mem (head + 16#64) 8 = b2 ∧ readLE t.mem (head + 24#64) 8 = c0 ∧
      readLE t.mem (head + 32#64) 8 = c1 ∧ readLE t.mem (head + 40#64) 8 = c2 ∧
      readLE t.mem (head + 48#64) 8 = a0 ∧ readLE t.mem (head + 56#64) 8 = a1 ∧
      readLE t.mem (head + 64#64) 8 = a2) := by
  obtain ⟨r2, -, -, r9, -⟩ := hold.all
  have fits := b.fits
  have small := b.small
  have room := b.room
  have first := b.first
  have last := b.last
  have alt := b.alt
  have altEnd := b.altEnd
  have ratio := b.ratio
  have ratioRead := b.ratioRead
  have v8 := field_access b.readVec b.evenVec 8#64 8 (by decide) (by decide)
  have v0 := first_access b.readVec b.evenVec 8 (by decide) (by decide)
  have R := b.read count 3 (by decide) fits
  have W := b.write count 3 (by decide) fits
  have F := b.frameAway (i := count) (j := 3) (by decide) fits
  have even := b.even count
  rw [← at_] at R W F even
  obtain ⟨⟨⟨R0, R1, R2⟩, R3, R4, R5⟩, R6, R7, R8⟩ := threeFields R even
  obtain ⟨⟨⟨W0, W1, W2⟩, W3, W4, W5⟩, W6, W7, W8⟩ := threeFields W even
  have test := manyBytes (count := count + 3) (k := 2) (by omega) (by omega)
  have found := indexInside (count := count + 3) (j := 3) (by omega) (by decide) (by omega)
  have elements := elementCount (count := count + 3) (by omega)
  have front := fromFront 3 at_
  have back := fromBack 3 at_
  have field := fromBackField 3 at_
  have third_ : rotSlice.base + 2794752#64 = thirdAt := by decide
  simp only [Nat.reduceMul, Nat.reducePow, Nat.reduceSub, BitVec.reduceToNat]
    at test found front back field
  refine enterSlice rotSlice rotCode 0 b.linked rfl (by decide) fun code ex => ?_
  rv_steps 2 code ex room [r2, r9, first, last, third_, ratio, X86.Counts.span,
    X86.Counts.distance, test, elements, found]
  refine enterSlice rotBodySlice rotBodyCode 0 b.linked rfl (by decide) fun code ex => ?_
  rv_steps 10 code ex room [r2, front, back, field,
    h0, h1, h2, h3, h4, h5, h6, h7, h8,
    alt, altEnd, X86.StackReads.beyond F, X86.StackReads.beyondTop F]
  refine ⟨_, .refl, ⟨⟨by dsimp only; decide, hold.keep (by simp [evalKept, put_apply])⟩, rfl, rfl,
    rfl, rfl⟩, by rv_moves, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rv_norm [BitVec.add_zero]

end BtcLean.Impl.ISA.RV64.CoreEval
