import BtcLean.Impl.ISA.RV64.CoreEvalPushPart

/-!
  # The two pushes of OP_2DUP on RV64

  Checked claims:
  * `twoDupPushA` and `twoDupPushB`: the code pushes the copies of the two
    elements. The second push goes on with the release of its vector.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend

set_option maxRecDepth 65536

private def pushRaw := isa_region coreRV64EvalScript 7824 280
private def stubARaw := isa_region coreRV64EvalScript 11644 8
private def fullARaw := isa_region coreRV64EvalScript 11650 24
private def smallARaw := isa_region coreRV64EvalScript 13338 22
private def stubBRaw := isa_region coreRV64EvalScript 11686 8
private def fullBRaw := isa_region coreRV64EvalScript 11818 28
private def smallBRaw := isa_region coreRV64EvalScript 13414 24
private def byteBRaw := isa_region coreRV64EvalScript 14362 26

private def pushCode := pushRaw.val
private def stubACode := stubARaw.val
private def fullACode := fullARaw.val
private def smallACode := smallARaw.val
private def stubBCode := stubBRaw.val
private def fullBCode := fullBRaw.val
private def smallBCode := smallBRaw.val
private def byteBCode := byteBRaw.val

private def pushSlice : Slice := ⟨7824, pushCode, by decide +kernel, _, by decide +kernel,
  pushRaw.property⟩
private def stubASlice : Slice := ⟨11644, stubACode, by decide +kernel, _, by decide +kernel,
  stubARaw.property⟩
private def fullASlice : Slice := ⟨11650, fullACode, by decide +kernel, _, by decide +kernel,
  fullARaw.property⟩
private def smallASlice : Slice := ⟨13338, smallACode, by decide +kernel, _, by decide +kernel,
  smallARaw.property⟩
private def stubBSlice : Slice := ⟨11686, stubBCode, by decide +kernel, _, by decide +kernel,
  stubBRaw.property⟩
private def fullBSlice : Slice := ⟨11818, fullBCode, by decide +kernel, _, by decide +kernel,
  fullBRaw.property⟩
private def smallBSlice : Slice := ⟨13414, smallBCode, by decide +kernel, _, by decide +kernel,
  smallBRaw.property⟩
private def byteBSlice : Slice := ⟨14362, byteBCode, by decide +kernel, _, by decide +kernel,
  byteBRaw.property⟩

private theorem aEnter : PushEnter 7824 7878 384#64 120#64 (atStop 14) [(20, third)] := by
  push_enter pushSlice pushCode 0 stubASlice stubACode 8

private theorem aTaken : ∀ p, TakenCode p (evalEntry + 7878#64) := by
  copy_taken pushSlice pushCode 54 56

private theorem aHold : PushHold 7878 7924 13338 384#64 120#64 [(20, third)]
    (fun place _ n => [(8, word n), (26, place), (20, third)])
    (fun place a n b =>
      [(15, b), (11, a), (14, 1#64), (8, word n), (26, place), (20, third)]) := by
  rv_push_hold pushSlice pushCode 56 2 2

private theorem aByte (place : Word) : ByteSite 13338 7926
    (fun a n b => [(15, b), (11, a), (14, 1#64), (8, word n), (26, place), (20, third)])
    (fun _ n b => [(15, b), (8, word n), (26, place), (20, third)]) := by
  copy_byte smallASlice smallACode 2

private theorem aBack (place : Word) : BackSite 7924 7926
    (fun _ n => [(8, word n), (26, place), (20, third)])
    (fun _ n b => [(15, b), (8, word n), (26, place), (20, third)]) := by
  copy_back pushSlice pushCode 100 102

private theorem aTail : PushTail 7926 384#64 (fun _ => True)
    (fun place _ n b => [(15, b), (8, word n), (26, place), (20, third)])
    (fun E _ _ v => Reach E 7942 (atEnd v.mem E.vec ++ [(20, third)]) v) := by
  push_tail pushSlice pushCode 102 118

private theorem aFull : PushFull 7824 11666 384#64 (atStop 14) [(20, third)] := by
  push_full pushSlice pushCode 0 fullASlice fullACode 1

private theorem aAfter : PushAfter 11666 384#64 [(20, third)]
    (fun E _ _ v => Reach E 7942 (atEnd v.mem E.vec ++ [(20, third)]) v) := by
  push_after fullASlice fullACode 16 1 22

/-- The first push of OP_2DUP. -/
theorem twoDupPushA : PushPart 7824 7878 7924 13338 11666 384#64 120#64 (atStop 14) [(20, third)]
    (fun place _ n => [(8, word n), (26, place), (20, third)])
    (fun place a n b => [(15, b), (11, a), (14, 1#64), (8, word n), (26, place), (20, third)])
    (fun E _ _ v => Reach E 7942 (atEnd v.mem E.vec ++ [(20, third)]) v) :=
  PushPart.code aEnter aTaken aHold (.ofTail aByte aTail fun _ _ => trivial) aBack aTail
    (fun _ _ => trivial) aFull aAfter (by decide) (by simp [saved])

private theorem bEnter : PushEnter 7942 7998 408#64 120#64 atEnd [(20, third)] := by
  push_enter pushSlice pushCode 118 stubBSlice stubBCode 8

private theorem bTaken : ∀ p, TakenCode p (evalEntry + 7998#64) := by
  copy_taken pushSlice pushCode 174 176

private theorem bHold : PushHold 7998 8048 13414 408#64 120#64 [(20, third)]
    (fun place a n => [(8, a), (25, word n), (26, place), (20, third)])
    (fun place a n b =>
      [(15, b), (14, 1#64), (8, a), (25, word n), (26, place), (20, third)]) := by
  rv_push_hold pushSlice pushCode 176 2 2

private theorem bFew : PushFew 13414 408#64 (fun place a n b =>
      [(15, b), (14, 1#64), (8, a), (25, word n), (26, place), (20, third)])
    (Freeing 8064 8078 [(20, third)]) := by
  push_few smallBSlice smallBCode 5 byteBSlice byteBCode pushSlice pushCode 238 240

private theorem bTail : PushTail 8048 408#64 (1 < ·)
    (fun place a n b => [(10, b), (8, a), (25, word n), (26, place), (20, third)])
    (Freeing 8064 8078 [(20, third)]) := by
  push_last pushSlice pushCode 224 240

private theorem bFull : PushFull 7942 11834 408#64 atEnd [(20, third)] := by
  push_full pushSlice pushCode 118 fullBSlice fullBCode 1

private theorem bAfter : PushAfter 11834 408#64 [(20, third)]
    (Freeing 8064 8078 [(20, third)]) := by
  push_after_last fullBSlice fullBCode 16

/-- The second push of OP_2DUP. -/
theorem twoDupPushB : PushPart 7942 7998 8048 13414 11834 408#64 120#64 atEnd [(20, third)]
    (fun place a n => [(8, a), (25, word n), (26, place), (20, third)])
    (fun place a n b => [(15, b), (14, 1#64), (8, a), (25, word n), (26, place), (20, third)])
    (Freeing 8064 8078 [(20, third)]) :=
  PushPart.code bEnter bTaken bHold bFew (fun _ => .here) bTail (fun _ => id) bFull bAfter
    (by decide) (by simp [saved])

end BtcLean.Impl.ISA.RV64.CoreEval
