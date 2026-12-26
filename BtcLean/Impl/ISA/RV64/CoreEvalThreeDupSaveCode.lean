import BtcLean.Impl.ISA.RV64.CoreEvalPushPart

/-!
  # The copies of OP_3DUP on RV64

  Checked claims:
  * `threeDupFew`: with fewer than three elements the handler fails.
  * `threeDupStart`: otherwise it finds the address of the first of them.
  * `threeDupSaveA`, `threeDupSaveB` and `threeDupSaveC`: the code copies the
    elements to the frame.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend

set_option maxRecDepth 65536

private def beginRaw := isa_region coreRV64EvalScript 4168 44
private def failRaw := isa_region coreRV64EvalScript 14806 20
private def bodyRaw := isa_region coreRV64EvalScript 6558 120
private def nextRaw := isa_region coreRV64EvalScript 9284 194
private def aStubRaw := isa_region coreRV64EvalScript 11022 8
private def aSmallRaw := isa_region coreRV64EvalScript 12586 20
private def bStubRaw := isa_region coreRV64EvalScript 11076 8
private def bSmallRaw := isa_region coreRV64EvalScript 12642 16
private def cStubRaw := isa_region coreRV64EvalScript 11098 8
private def cSmallRaw := isa_region coreRV64EvalScript 12890 16

private def beginCode := beginRaw.val
private def failCode := failRaw.val
private def bodyCode := bodyRaw.val
private def nextCode := nextRaw.val
private def aStubCode := aStubRaw.val
private def aSmallCode := aSmallRaw.val
private def bStubCode := bStubRaw.val
private def bSmallCode := bSmallRaw.val
private def cStubCode := cStubRaw.val
private def cSmallCode := cSmallRaw.val

private def beginSlice : Slice := ⟨4168, beginCode, by decide +kernel, _, by decide +kernel,
  beginRaw.property⟩
private def failSlice : Slice := ⟨14806, failCode, by decide +kernel, _, by decide +kernel,
  failRaw.property⟩
private def bodySlice : Slice := ⟨6558, bodyCode, by decide +kernel, _, by decide +kernel,
  bodyRaw.property⟩
private def nextSlice : Slice := ⟨9284, nextCode, by decide +kernel, _, by decide +kernel,
  nextRaw.property⟩
private def aStubSlice : Slice := ⟨11022, aStubCode, by decide +kernel, _, by decide +kernel,
  aStubRaw.property⟩
private def aSmallSlice : Slice := ⟨12586, aSmallCode, by decide +kernel, _, by decide +kernel,
  aSmallRaw.property⟩
private def bStubSlice : Slice := ⟨11076, bStubCode, by decide +kernel, _, by decide +kernel,
  bStubRaw.property⟩
private def bSmallSlice : Slice := ⟨12642, bSmallCode, by decide +kernel, _, by decide +kernel,
  bSmallRaw.property⟩
private def cStubSlice : Slice := ⟨11098, cStubCode, by decide +kernel, _, by decide +kernel,
  cStubRaw.property⟩
private def cSmallSlice : Slice := ⟨12890, cSmallCode, by decide +kernel, _, by decide +kernel,
  cSmallRaw.property⟩

/-- OP_3DUP finds too few elements. -/
theorem threeDupFew : FewCode 4168 2 := by
  rv_few_code 2 beginSlice beginCode failSlice failCode 2794544

/-- OP_3DUP finds the address of the first element that it copies. -/
theorem threeDupStart : CopyStart 4168 6564 3 := by
  start_code 3 2 beginSlice beginCode 2794544 bodySlice bodyCode 6

private theorem aEnter : SaveEnter 6564 6604 25 432#64 [(20, third)] := by
  save_enter bodySlice bodyCode 6 aStubSlice aStubCode 432 5

private theorem aTaken : ∀ p, TakenCode p (evalEntry + 6604#64) := by
  copy_taken bodySlice bodyCode 46 48

private theorem aHold : SaveHold 6604 6646 12586 25 432#64 [(20, third)]
    (fun n => [(25, word n), (20, third)])
    (fun a n b => [(15, b), (11, a), (14, 1#64), (25, word n), (20, third)]) := by
  rv_save_hold bodySlice bodyCode 48 2 2

private theorem aByte : ByteSite 12586 6648
    (fun a n b => [(15, b), (11, a), (14, 1#64), (25, word n), (20, third)])
    (fun _ n b => [(15, b), (25, word n), (20, third)]) := by
  copy_byte aSmallSlice aSmallCode 2

private theorem aBack : BackSite 6646 6648 (fun _ n => [(25, word n), (20, third)])
    (fun _ n b => [(15, b), (25, word n), (20, third)]) := by
  copy_back bodySlice bodyCode 88 90

private theorem aTail : SaveTail 6648 3 432#64 (fun _ => True)
    (fun _ n b => [(15, b), (25, word n), (20, third)])
    (fun E src _ => Reach E 9290 [(8, src + 24#64), (20, third)]) := by
  copy_next 3 2 bodySlice bodyCode 90 nextSlice nextCode 6

/-- The first copy of OP_3DUP. -/
theorem threeDupSaveA : SavePart 6564 6604 6646 12586 25 3 432#64 [(20, third)]
    (fun n => [(25, word n), (20, third)])
    (fun a n b => [(15, b), (11, a), (14, 1#64), (25, word n), (20, third)])
    (fun E src _ => Reach E 9290 [(8, src + 24#64), (20, third)]) :=
  SaveSite.same aEnter aTaken aHold aByte aBack aTail (by decide) (by decide)
    (by simp [saved])

private theorem bEnter : SaveEnter 9290 9326 25 456#64 [(20, third)] := by
  save_enter nextSlice nextCode 6 bStubSlice bStubCode 456 4

private theorem bTaken : ∀ p, TakenCode p (evalEntry + 9326#64) := by
  copy_taken nextSlice nextCode 42 44

private theorem bHold : SaveHold 9326 9364 12642 25 456#64 [(20, third)]
    (fun n => [(25, word n), (20, third)])
    (fun a n b => [(15, b), (11, a), (14, 1#64), (25, word n), (20, third)]) := by
  rv_save_hold nextSlice nextCode 44 1 2

private theorem bByte : ByteSite 12642 9366
    (fun a n b => [(15, b), (11, a), (14, 1#64), (25, word n), (20, third)])
    (fun _ n b => [(15, b), (25, word n), (20, third)]) := by
  copy_byte bSmallSlice bSmallCode 1

private theorem bBack : BackSite 9364 9366 (fun _ n => [(25, word n), (20, third)])
    (fun _ n b => [(15, b), (25, word n), (20, third)]) := by
  copy_back nextSlice nextCode 80 82

private theorem bTail : SaveTail 9366 2 456#64 (fun _ => True)
    (fun _ n b => [(15, b), (25, word n), (20, third)])
    (fun E src _ => Reach E 9390 [(8, src + 24#64), (20, third)]) := by
  copy_last 2 nextSlice nextCode 82 106

/-- The second copy of OP_3DUP. -/
theorem threeDupSaveB : SavePart 9290 9326 9364 12642 25 2 456#64 [(20, third)]
    (fun n => [(25, word n), (20, third)])
    (fun a n b => [(15, b), (11, a), (14, 1#64), (25, word n), (20, third)])
    (fun E src _ => Reach E 9390 [(8, src + 24#64), (20, third)]) :=
  SaveSite.same bEnter bTaken bHold bByte bBack bTail (by decide) (by decide)
    (by simp [saved])

private theorem cEnter : SaveEnter 9390 9426 25 480#64 [(20, third)] := by
  save_enter nextSlice nextCode 106 cStubSlice cStubCode 480 4

private theorem cTaken : ∀ p, TakenCode p (evalEntry + 9426#64) := by
  copy_taken nextSlice nextCode 142 144

private theorem cHold : SaveHold 9426 9460 12890 25 480#64 [(20, third)]
    (fun n => [(8, word n), (20, third)])
    (fun a n b => [(15, b), (11, a), (14, 1#64), (8, word n), (20, third)]) := by
  rv_save_hold nextSlice nextCode 144 1 2

private theorem cByte : ByteSite 12890 9462
    (fun a n b => [(15, b), (11, a), (14, 1#64), (8, word n), (20, third)])
    (fun _ n b => [(15, b), (8, word n), (20, third)]) := by
  copy_byte cSmallSlice cSmallCode 1

private theorem cBack : BackSite 9460 9462 (fun _ n => [(8, word n), (20, third)])
    (fun _ n b => [(15, b), (8, word n), (20, third)]) := by
  copy_back nextSlice nextCode 176 178

private theorem cTail : SaveTail 9462 1 480#64 (fun _ => True)
    (fun _ n b => [(15, b), (8, word n), (20, third)])
    (fun E _ _ v => Reach E 9472 (atStop 14 v.mem E.vec ++ [(20, third)]) v) := by
  copy_ends nextSlice nextCode 178 188

/-- The third copy of OP_3DUP. -/
theorem threeDupSaveC : SavePart 9390 9426 9460 12890 25 1 480#64 [(20, third)]
    (fun n => [(8, word n), (20, third)])
    (fun a n b => [(15, b), (11, a), (14, 1#64), (8, word n), (20, third)])
    (fun E _ _ v => Reach E 9472 (atStop 14 v.mem E.vec ++ [(20, third)]) v) :=
  SaveSite.same cEnter cTaken cHold cByte cBack cTail (by decide) (by decide)
    (by simp [saved])

end BtcLean.Impl.ISA.RV64.CoreEval
