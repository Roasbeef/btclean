import BtcLean.Impl.ISA.RV64.CoreEvalPushPart

/-!
  # The copies of OP_2OVER on RV64

  Checked claims:
  * `twoOverFew`: with fewer than four elements the handler fails.
  * `twoOverStart`: otherwise it finds the address of the fourth element from
    the end.
  * `twoOverSaveA` and `twoOverSaveB`: the code copies this element and the
    next one to the frame.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend

set_option maxRecDepth 65536

private def beginRaw := isa_region coreRV64EvalScript 4902 44
private def failRaw := isa_region coreRV64EvalScript 14572 20
private def bodyRaw := isa_region coreRV64EvalScript 8158 126
private def nextRaw := isa_region coreRV64EvalScript 8884 112
private def aStubRaw := isa_region coreRV64EvalScript 11004 8
private def aSmallRaw := isa_region coreRV64EvalScript 12658 22
private def bStubRaw := isa_region coreRV64EvalScript 11086 8
private def bSmallRaw := isa_region coreRV64EvalScript 12922 16

private def beginCode := beginRaw.val
private def failCode := failRaw.val
private def bodyCode := bodyRaw.val
private def nextCode := nextRaw.val
private def aStubCode := aStubRaw.val
private def aSmallCode := aSmallRaw.val
private def bStubCode := bStubRaw.val
private def bSmallCode := bSmallRaw.val

private def beginSlice : Slice := ⟨4902, beginCode, by decide +kernel, _, by decide +kernel,
  beginRaw.property⟩
private def failSlice : Slice := ⟨14572, failCode, by decide +kernel, _, by decide +kernel,
  failRaw.property⟩
private def bodySlice : Slice := ⟨8158, bodyCode, by decide +kernel, _, by decide +kernel,
  bodyRaw.property⟩
private def nextSlice : Slice := ⟨8884, nextCode, by decide +kernel, _, by decide +kernel,
  nextRaw.property⟩
private def aStubSlice : Slice := ⟨11004, aStubCode, by decide +kernel, _, by decide +kernel,
  aStubRaw.property⟩
private def aSmallSlice : Slice := ⟨12658, aSmallCode, by decide +kernel, _, by decide +kernel,
  aSmallRaw.property⟩
private def bStubSlice : Slice := ⟨11086, bStubCode, by decide +kernel, _, by decide +kernel,
  bStubRaw.property⟩
private def bSmallSlice : Slice := ⟨12922, bSmallCode, by decide +kernel, _, by decide +kernel,
  bSmallRaw.property⟩

/-- OP_2OVER finds too few elements. -/
theorem twoOverFew : FewCode 4902 3 := by
  rv_few_code 3 beginSlice beginCode failSlice failCode 2793810

/-- OP_2OVER finds the address of the first element that it copies. -/
theorem twoOverStart : CopyStart 4902 8164 4 := by
  start_code 4 3 beginSlice beginCode 2793810 bodySlice bodyCode 6

private theorem aEnter : SaveEnter 8164 8204 25 504#64 [(20, third)] := by
  save_enter bodySlice bodyCode 6 aStubSlice aStubCode 504 4

private theorem aTaken : ∀ p, TakenCode p (evalEntry + 8204#64) := by
  copy_taken bodySlice bodyCode 46 48

private theorem aHold : SaveHold 8204 8250 12658 25 504#64 [(20, third)]
    (fun n => [(25, word n), (20, third)])
    (fun a n b => [(15, b), (11, a), (14, 1#64), (25, word n), (20, third)]) := by
  rv_save_hold bodySlice bodyCode 48 2 2

private theorem aByte : ByteSite 12658 8252
    (fun a n b => [(15, b), (11, a), (14, 1#64), (25, word n), (20, third)])
    (fun _ n b => [(15, b), (25, word n), (20, third)]) := by
  copy_byte aSmallSlice aSmallCode 2

private theorem aBack : BackSite 8250 8252 (fun _ n => [(25, word n), (20, third)])
    (fun _ n b => [(15, b), (25, word n), (20, third)]) := by
  copy_back bodySlice bodyCode 92 94

private theorem aTail : SaveTail 8252 4 504#64 (fun _ => True)
    (fun _ n b => [(15, b), (25, word n), (20, third)])
    (fun E src _ => Reach E 8890 [(8, src + 24#64), (20, third)]) := by
  copy_next 4 3 bodySlice bodyCode 94 nextSlice nextCode 6

/-- The first copy of OP_2OVER. -/
theorem twoOverSaveA : SavePart 8164 8204 8250 12658 25 4 504#64 [(20, third)]
    (fun n => [(25, word n), (20, third)])
    (fun a n b => [(15, b), (11, a), (14, 1#64), (25, word n), (20, third)])
    (fun E src _ => Reach E 8890 [(8, src + 24#64), (20, third)]) :=
  SaveSite.same aEnter aTaken aHold aByte aBack aTail (by decide) (by decide)
    (by simp [saved])

private theorem bEnter : SaveEnter 8890 8932 25 528#64 [(20, third)] := by
  save_enter nextSlice nextCode 6 bStubSlice bStubCode 528 4

private theorem bTaken : ∀ p, TakenCode p (evalEntry + 8932#64) := by
  copy_taken nextSlice nextCode 48 50

private theorem bHold : SaveHold 8932 8976 12922 25 528#64 [(20, third)]
    (fun n => [(8, word n), (20, third)])
    (fun a n b => [(15, b), (11, a), (14, 1#64), (8, word n), (20, third)]) := by
  rv_save_hold nextSlice nextCode 50 2 2

private theorem bByte : ByteSite 12922 8978
    (fun a n b => [(15, b), (11, a), (14, 1#64), (8, word n), (20, third)])
    (fun _ n b => [(15, b), (8, word n), (20, third)]) := by
  copy_byte bSmallSlice bSmallCode 1

private theorem bBack : BackSite 8976 8978 (fun _ n => [(8, word n), (20, third)])
    (fun _ n b => [(15, b), (8, word n), (20, third)]) := by
  copy_back nextSlice nextCode 92 94

private theorem bTail : SaveTail 8978 3 528#64 (fun _ => True)
    (fun _ n b => [(15, b), (8, word n), (20, third)])
    (fun E _ _ v => Reach E 8990 (atStop 14 v.mem E.vec ++ [(20, third)]) v) := by
  copy_ends nextSlice nextCode 94 106

/-- The second copy of OP_2OVER. -/
theorem twoOverSaveB : SavePart 8890 8932 8976 12922 25 3 528#64 [(20, third)]
    (fun n => [(8, word n), (20, third)])
    (fun a n b => [(15, b), (11, a), (14, 1#64), (8, word n), (20, third)])
    (fun E _ _ v => Reach E 8990 (atStop 14 v.mem E.vec ++ [(20, third)]) v) :=
  SaveSite.same bEnter bTaken bHold bByte bBack bTail (by decide) (by decide)
    (by simp [saved])

end BtcLean.Impl.ISA.RV64.CoreEval
