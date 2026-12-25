import BtcLean.Impl.ISA.RV64.CoreEvalPushPart

/-!
  # The two copies of OP_2DUP on RV64

  Checked claims:
  * `twoDupFew`: with fewer than two elements the handler fails.
  * `twoDupStart`: otherwise it finds the address of the first element.
  * `twoDupSaveA` and `twoDupSaveB`: the code copies both elements to the
    frame.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)

set_option maxRecDepth 65536

private def bodyRaw := isa_region coreRV64EvalScript 7628 200
private def stubRaw := isa_region coreRV64EvalScript 11010 8
private def byteRaw := isa_region coreRV64EvalScript 12606 20
private def stub'Raw := isa_region coreRV64EvalScript 11080 8
private def byte'Raw := isa_region coreRV64EvalScript 12684 22
private def beginRaw := isa_region coreRV64EvalScript 4226 44
private def failRaw := isa_region coreRV64EvalScript 14148 20

private def bodyCode := bodyRaw.val
private def stubCode := stubRaw.val
private def byteCode := byteRaw.val
private def stub'Code := stub'Raw.val
private def byte'Code := byte'Raw.val
private def beginCode := beginRaw.val
private def failCode := failRaw.val

private def bodySlice : Slice := ⟨7628, bodyCode, by decide +kernel, _, by decide +kernel,
  bodyRaw.property⟩
private def stubSlice : Slice := ⟨11010, stubCode, by decide +kernel, _, by decide +kernel,
  stubRaw.property⟩
private def byteSlice : Slice := ⟨12606, byteCode, by decide +kernel, _, by decide +kernel,
  byteRaw.property⟩
private def stub'Slice : Slice := ⟨11080, stub'Code, by decide +kernel, _, by decide +kernel,
  stub'Raw.property⟩
private def byte'Slice : Slice := ⟨12684, byte'Code, by decide +kernel, _, by decide +kernel,
  byte'Raw.property⟩
private def beginSlice : Slice := ⟨4226, beginCode, by decide +kernel, _, by decide +kernel,
  beginRaw.property⟩
private def failSlice : Slice := ⟨14148, failCode, by decide +kernel, _, by decide +kernel,
  failRaw.property⟩

/-- OP_2DUP finds fewer than two elements. -/
theorem twoDupFew : FewCode 4226 1 := by
  few_code 1 beginSlice beginCode failSlice failCode 2794486

private theorem aEnter : SaveEnter 7634 7670 25 384#64 [(20, third)] := by
  save_enter bodySlice bodyCode 6 stubSlice stubCode 384 4

private theorem aTaken : ∀ p, TakenCode p (evalEntry + 7670#64) := by
  copy_taken bodySlice bodyCode 42 44

private theorem aHold : SaveHold 7670 7712 12606 25 384#64 [(20, third)]
    (fun n => [(25, word n), (20, third)])
    (fun a n b => [(15, b), (11, a), (14, 1#64), (25, word n), (20, third)]) := by
  save_hold bodySlice bodyCode 44 2 2

private theorem aByte : ByteSite 12606 7714
    (fun a n b => [(15, b), (11, a), (14, 1#64), (25, word n), (20, third)])
    (fun _ n b => [(15, b), (25, word n), (20, third)]) := by
  copy_byte byteSlice byteCode 2

private theorem aBack : BackSite 7712 7714 (fun _ n => [(25, word n), (20, third)])
    (fun _ n b => [(15, b), (25, word n), (20, third)]) := by
  copy_back bodySlice bodyCode 84 86

private theorem aTail : SaveTail 7714 2 384#64 (fun _ => True)
    (fun _ n b => [(15, b), (25, word n), (20, third)])
    (fun E src _ => Reach E 7738 [(8, src + 24#64), (20, third)]) := by
  intro p E out src ptr b count total cap len t at_ size short _ body ready
  subst size
  obtain ⟨pc, r, m⟩ := t
  obtain ⟨⟨pcE, hold⟩, regs⟩ := ready
  dsimp only at *
  subst pcE
  simp only [Regs, List.forall_mem_cons] at regs
  obtain ⟨r2, -, -, r9, -⟩ := hold.all
  have room := body.room
  have first := body.first
  have last := body.last
  have fits := body.fits
  have small := body.small
  have v8 := field_access body.readVec body.evenVec 8#64 8 (by decide) (by decide)
  have v0 := first_access body.readVec body.evenVec 8 (by decide) (by decide)
  have differ := X86.Counts.differ out (n := 24 * (count + 2)) (by omega) (by omega)
  have front := fromFront 2 at_
  simp only [Nat.reduceMul] at front
  refine enterSlice bodySlice bodyCode 86 body.linked rfl (by decide) fun code ex => ?_
  rv_steps 3 code ex room [r2, r9, first, last, regs, bne, differ, X86.Counts.span,
    X86.Counts.distance] 110
  exact ⟨_, .refl, by rv_norm [BitVec.add_zero], ⟨by dsimp only; decide,
    hold.keep (by simp [evalKept, put_apply])⟩, by simp [Regs, put_apply, regs, front]⟩

/-- The first copy of OP_2DUP. -/
theorem twoDupSaveA : SavePart 7634 7670 7712 12606 25 2 384#64 [(20, third)]
    (fun n => [(25, word n), (20, third)])
    (fun a n b => [(15, b), (11, a), (14, 1#64), (25, word n), (20, third)])
    (fun E src _ => Reach E 7738 [(8, src + 24#64), (20, third)]) :=
  SaveSite.same aEnter aTaken aHold aByte aBack aTail (by decide) (by decide) (by simp [saved])

private theorem bEnter : SaveEnter 7738 7774 25 408#64 [(20, third)] := by
  save_enter bodySlice bodyCode 110 stub'Slice stub'Code 408 4

private theorem bTaken : ∀ p, TakenCode p (evalEntry + 7774#64) := by
  copy_taken bodySlice bodyCode 146 148

private theorem bHold : SaveHold 7774 7812 12684 25 408#64 [(20, third)]
    (fun n => [(8, word n), (20, third)])
    (fun a n b => [(15, b), (11, a), (14, 1#64), (8, word n), (20, third)]) := by
  save_hold bodySlice bodyCode 148 2 2

private theorem bByte : ByteSite 12684 7814
    (fun a n b => [(15, b), (11, a), (14, 1#64), (8, word n), (20, third)])
    (fun _ n b => [(15, b), (8, word n), (20, third)]) := by
  copy_byte byte'Slice byte'Code 2

private theorem bBack : BackSite 7812 7814 (fun _ n => [(8, word n), (20, third)])
    (fun _ n b => [(15, b), (8, word n), (20, third)]) := by
  copy_back bodySlice bodyCode 184 186

private theorem bTail : SaveTail 7814 1 408#64 (fun _ => True)
    (fun _ n b => [(15, b), (8, word n), (20, third)])
    (fun E _ _ v => Reach E 7824 (atStop 14 v.mem E.vec ++ [(20, third)]) v) := by
  copy_ends bodySlice bodyCode 186 196

/-- The second copy of OP_2DUP. -/
theorem twoDupSaveB : SavePart 7738 7774 7812 12684 25 1 408#64 [(20, third)]
    (fun n => [(8, word n), (20, third)])
    (fun a n b => [(15, b), (11, a), (14, 1#64), (8, word n), (20, third)])
    (fun E _ _ v => Reach E 7824 (atStop 14 v.mem E.vec ++ [(20, third)]) v) :=
  SaveSite.same bEnter bTaken bHold bByte bBack bTail (by decide) (by decide) (by simp [saved])

/-- OP_2DUP finds the address of the first element. -/
theorem twoDupStart : CopyStart 4226 7634 2 := by
  start_code 2 1 beginSlice beginCode 2794486 bodySlice bodyCode 6

end BtcLean.Impl.ISA.RV64.CoreEval
