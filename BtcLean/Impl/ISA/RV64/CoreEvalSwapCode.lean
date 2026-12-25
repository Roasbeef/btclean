import BtcLean.Impl.ISA.RV64.CoreEvalMoveSteps

/-!
  # The code of OP_SWAP on RV64

  Checked claims:
  * `swapFew`: with fewer than two elements the handler fails.
  * `swapMove`: otherwise it writes the headers in the new order.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

set_option maxRecDepth 65536

private def swapRaw := isa_region coreRV64EvalScript 3904 40
private def swapBodyRaw := isa_region coreRV64EvalScript 5960 54
private def swapFailRaw := isa_region coreRV64EvalScript 14446 20

private def swapCode := swapRaw.val
private def swapBodyCode := swapBodyRaw.val
private def swapFailCode := swapFailRaw.val

private def swapSlice : Slice := ⟨3904, swapCode, by decide +kernel, _, by decide +kernel,
  swapRaw.property⟩
private def swapBodySlice : Slice := ⟨5960, swapBodyCode, by decide +kernel, _,
  by decide +kernel, swapBodyRaw.property⟩
private def swapFailSlice : Slice := ⟨14446, swapFailCode, by decide +kernel, _,
  by decide +kernel, swapFailRaw.property⟩

variable {p : Permissions} {m : Memory} {E : EvalCall} {out head : Word}
  {r : Nat → Word} {count cap : Nat}

/-- OP_SWAP finds too few elements. -/
theorem swapFew : FewCode 3904 1 := by
  rv_few_code 1 swapSlice swapCode swapFailSlice swapFailCode 2794808

/-- OP_SWAP exchanges the top two headers. -/
theorem swapMove {a0 a1 a2 b0 b1 b2 : Word}
    (b : Body p m E out (count + 2) cap)
    (hold : EvalHold E r) (at_ : head = out + word (24 * count))
    (h0 : readLE m head 8 = a0) (h1 : readLE m (head + 8#64) 8 = a1)
    (h2 : readLE m (head + 16#64) 8 = a2) (h3 : readLE m (head + 24#64) 8 = b0)
    (h4 : readLE m (head + 32#64) 8 = b1) (h5 : readLE m (head + 40#64) 8 = b2) :
    CheckedArrives p ⟨evalEntry + 3904, r, m⟩ (fun t => Recounted E (count + 2) t ∧
      Changes [(head, 48)] m t.mem ∧
      readLE t.mem head 8 = b0 ∧ readLE t.mem (head + 8#64) 8 = b1 ∧
      readLE t.mem (head + 16#64) 8 = b2 ∧ readLE t.mem (head + 24#64) 8 = a0 ∧
      readLE t.mem (head + 32#64) 8 = a1 ∧ readLE t.mem (head + 40#64) 8 = a2) := by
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
  have R := b.read count 2 (by decide) fits
  have W := b.write count 2 (by decide) fits
  have F := b.frameAway (i := count) (j := 2) (by decide) fits
  have even := b.even count
  rw [← at_] at R W F even
  obtain ⟨⟨R0, R1, R2⟩, R3, R4, R5⟩ := twoFields R even
  obtain ⟨⟨W0, W1, W2⟩, W3, W4, W5⟩ := twoFields W even
  have test := manyBytes (count := count + 2) (k := 1) (by omega) (by omega)
  have found := indexInside (count := count + 2) (j := 2) (by omega) (by decide) (by omega)
  have elements := elementCount (count := count + 2) (by omega)
  have front := fromFront 2 at_
  have back := fromBack 2 at_
  have field := fromBackField 2 at_
  have third_ : swapSlice.base + 2794808#64 = thirdAt := by decide
  simp only [Nat.reduceMul, Nat.reducePow, Nat.reduceSub, BitVec.reduceToNat]
    at test found front back field
  refine enterSlice swapSlice swapCode 0 b.linked rfl (by decide) fun code ex => ?_
  rv_steps 2 code ex room [r2, r9, first, last, third_, ratio, X86.Counts.span,
    X86.Counts.distance, test, elements, found]
  refine enterSlice swapBodySlice swapBodyCode 0 b.linked rfl (by decide) fun code ex => ?_
  rv_steps 7 code ex room [r2, front, back, field,
    h0, h1, h2, h3, h4, h5,
    alt, altEnd, X86.StackReads.beyond F, X86.StackReads.beyondTop F]
  refine ⟨_, .refl, ⟨⟨by dsimp only; decide, hold.keep (by simp [evalKept, put_apply])⟩, rfl, rfl,
    rfl, rfl⟩, by rv_moves, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rv_norm [BitVec.add_zero]

end BtcLean.Impl.ISA.RV64.CoreEval
