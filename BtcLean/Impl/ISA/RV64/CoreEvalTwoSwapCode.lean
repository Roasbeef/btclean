import BtcLean.Impl.ISA.RV64.CoreEvalMoveSteps

/-!
  # The code of OP_2SWAP on RV64

  Checked claims:
  * `twoSwapFew`: with fewer than four elements the handler fails.
  * `twoSwapMove`: otherwise it writes the headers in the new order.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

set_option maxRecDepth 65536

private def twoSwapRaw := isa_region coreRV64EvalScript 2920 42
private def twoSwapBodyRaw := isa_region coreRV64EvalScript 6446 112
private def twoSwapFailRaw := isa_region coreRV64EvalScript 14088 20

private def twoSwapCode := twoSwapRaw.val
private def twoSwapBodyCode := twoSwapBodyRaw.val
private def twoSwapFailCode := twoSwapFailRaw.val

private def twoSwapSlice : Slice := ⟨2920, twoSwapCode, by decide +kernel, _, by decide +kernel,
  twoSwapRaw.property⟩
private def twoSwapBodySlice : Slice := ⟨6446, twoSwapBodyCode, by decide +kernel, _,
  by decide +kernel, twoSwapBodyRaw.property⟩
private def twoSwapFailSlice : Slice := ⟨14088, twoSwapFailCode, by decide +kernel, _,
  by decide +kernel, twoSwapFailRaw.property⟩

variable {p : Permissions} {m : Memory} {E : EvalCall} {out head : Word}
  {r : Nat → Word} {count cap : Nat}

/-- OP_2SWAP finds too few elements. -/
theorem twoSwapFew : FewCode 2920 3 := by
  rv_few_code 3 twoSwapSlice twoSwapCode twoSwapFailSlice twoSwapFailCode 2795792

/-- OP_2SWAP exchanges the top two pairs of headers. -/
theorem twoSwapMove {a0 a1 a2 b0 b1 b2 c0 c1 c2 d0 d1 d2 : Word}
    (b : Body p m E out (count + 4) cap)
    (hold : EvalHold E r) (at_ : head = out + word (24 * count))
    (h0 : readLE m head 8 = a0) (h1 : readLE m (head + 8#64) 8 = a1)
    (h2 : readLE m (head + 16#64) 8 = a2) (h3 : readLE m (head + 24#64) 8 = b0)
    (h4 : readLE m (head + 32#64) 8 = b1) (h5 : readLE m (head + 40#64) 8 = b2)
    (h6 : readLE m (head + 48#64) 8 = c0) (h7 : readLE m (head + 56#64) 8 = c1)
    (h8 : readLE m (head + 64#64) 8 = c2) (h9 : readLE m (head + 72#64) 8 = d0)
    (h10 : readLE m (head + 80#64) 8 = d1) (h11 : readLE m (head + 88#64) 8 = d2) :
    CheckedArrives p ⟨evalEntry + 2920, r, m⟩ (fun t => Recounted E (count + 4) t ∧
      Changes [(head, 96)] m t.mem ∧
      readLE t.mem head 8 = c0 ∧ readLE t.mem (head + 8#64) 8 = c1 ∧
      readLE t.mem (head + 16#64) 8 = c2 ∧ readLE t.mem (head + 24#64) 8 = d0 ∧
      readLE t.mem (head + 32#64) 8 = d1 ∧ readLE t.mem (head + 40#64) 8 = d2 ∧
      readLE t.mem (head + 48#64) 8 = a0 ∧ readLE t.mem (head + 56#64) 8 = a1 ∧
      readLE t.mem (head + 64#64) 8 = a2 ∧ readLE t.mem (head + 72#64) 8 = b0 ∧
      readLE t.mem (head + 80#64) 8 = b1 ∧ readLE t.mem (head + 88#64) 8 = b2) := by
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
  have R := b.read count 4 (by decide) fits
  have W := b.write count 4 (by decide) fits
  have F := b.frameAway (i := count) (j := 4) (by decide) fits
  have even := b.even count
  rw [← at_] at R W F even
  obtain ⟨⟨⟨⟨R0, R1, R2⟩, R3, R4, R5⟩, R6, R7, R8⟩, R9, R10, R11⟩ := fourFields R even
  obtain ⟨⟨⟨⟨W0, W1, W2⟩, W3, W4, W5⟩, W6, W7, W8⟩, W9, W10, W11⟩ := fourFields W even
  have test := manyBytes (count := count + 4) (k := 3) (by omega) (by omega)
  have found := indexInside (count := count + 4) (j := 4) (by omega) (by decide) (by omega)
  have elements := elementCount (count := count + 4) (by omega)
  have front := fromFront 4 at_
  have back := fromBack 4 at_
  have field := fromBackField 4 at_
  have third_ : twoSwapSlice.base + 2795792#64 = thirdAt := by decide
  simp only [Nat.reduceMul, Nat.reducePow, Nat.reduceSub, BitVec.reduceToNat]
    at test found front back field
  refine enterSlice twoSwapSlice twoSwapCode 0 b.linked rfl (by decide) fun code ex => ?_
  rv_steps 2 code ex room [r2, r9, first, last, third_, ratio, X86.Counts.span,
    X86.Counts.distance, test, elements, found]
  refine enterSlice twoSwapBodySlice twoSwapBodyCode 0 b.linked rfl (by decide) fun code ex => ?_
  rv_steps 13 code ex room [r2, front, back, field,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    alt, altEnd, X86.StackReads.beyond F, X86.StackReads.beyondTop F]
  refine ⟨_, .refl, ⟨⟨by dsimp only; decide, hold.keep (by simp [evalKept, put_apply])⟩, rfl, rfl,
    rfl, rfl⟩, by rv_moves, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rv_norm [BitVec.add_zero]

end BtcLean.Impl.ISA.RV64.CoreEval
