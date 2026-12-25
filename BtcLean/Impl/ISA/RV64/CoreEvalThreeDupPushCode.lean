import BtcLean.Impl.ISA.RV64.CoreEvalPushPart

/-!
  # The first two pushes of OP_3DUP on RV64

  Checked claims:
  * `threeDupPushA` and `threeDupPushB`: the code pushes the copies of the
    first two elements.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend

set_option maxRecDepth 65536

private def pushRaw := isa_region coreRV64EvalScript 9472 242
private def aStubRaw := isa_region coreRV64EvalScript 11784 8
private def aFullRaw := isa_region coreRV64EvalScript 11790 28
private def aSmallRaw := isa_region coreRV64EvalScript 13358 16
private def bStubRaw := isa_region coreRV64EvalScript 11870 8
private def bFullRaw := isa_region coreRV64EvalScript 11876 28
private def bSmallRaw := isa_region coreRV64EvalScript 13374 16

private def pushCode := pushRaw.val
private def aStubCode := aStubRaw.val
private def aFullCode := aFullRaw.val
private def aSmallCode := aSmallRaw.val
private def bStubCode := bStubRaw.val
private def bFullCode := bFullRaw.val
private def bSmallCode := bSmallRaw.val

private def pushSlice : Slice := ⟨9472, pushCode, by decide +kernel, _, by decide +kernel,
  pushRaw.property⟩
private def aStubSlice : Slice := ⟨11784, aStubCode, by decide +kernel, _, by decide +kernel,
  aStubRaw.property⟩
private def aFullSlice : Slice := ⟨11790, aFullCode, by decide +kernel, _, by decide +kernel,
  aFullRaw.property⟩
private def aSmallSlice : Slice := ⟨13358, aSmallCode, by decide +kernel, _, by decide +kernel,
  aSmallRaw.property⟩
private def bStubSlice : Slice := ⟨11870, bStubCode, by decide +kernel, _, by decide +kernel,
  bStubRaw.property⟩
private def bFullSlice : Slice := ⟨11876, bFullCode, by decide +kernel, _, by decide +kernel,
  bFullRaw.property⟩
private def bSmallSlice : Slice := ⟨13374, bSmallCode, by decide +kernel, _, by decide +kernel,
  bSmallRaw.property⟩

private theorem aEnter : PushEnter 9472 9530 432#64 128#64 (atStop 14) [(20, third)] := by
  push_enter pushSlice pushCode 0 aStubSlice aStubCode 9

private theorem aTaken : ∀ p, TakenCode p (evalEntry + 9530#64) := by
  copy_taken pushSlice pushCode 58 60

private theorem aHold : PushHold 9530 9572 13358 432#64 128#64 [(20, third)]
    (fun place _ n => [(8, word n), (26, place), (20, third)])
    (fun place a n b => [(15, b), (11, a), (14, 1#64), (8, word n), (26, place), (20, third)]) := by
  rv_push_hold pushSlice pushCode 60 1 2

private theorem aByte (place : Word) : ByteSite 13358 9574
    (fun a n b => [(15, b), (11, a), (14, 1#64), (8, word n), (26, place), (20, third)])
    (fun _ n b => [(15, b), (8, word n), (26, place), (20, third)]) := by
  copy_byte aSmallSlice aSmallCode 1

private theorem aBack (place : Word) : BackSite 9572 9574
    (fun _ n => [(8, word n), (26, place), (20, third)])
    (fun _ n b => [(15, b), (8, word n), (26, place), (20, third)]) := by
  copy_back pushSlice pushCode 100 102

private theorem aTail : PushTail 9574 432#64 (fun _ => True)
    (fun place _ n b => [(15, b), (8, word n), (26, place), (20, third)])
    (fun E _ _ v => Reach E 9590 (atEnd v.mem E.vec ++ [(20, third)]) v) := by
  push_tail pushSlice pushCode 102 118

private theorem aFull : PushFull 9472 11810 432#64 (atStop 14) [(20, third)] := by
  push_full pushSlice pushCode 0 aFullSlice aFullCode 2

private theorem aAfter : PushAfter 11810 432#64 [(20, third)]
    (fun E _ _ v => Reach E 9590 (atEnd v.mem E.vec ++ [(20, third)]) v) := by
  push_after aFullSlice aFullCode 20 1 26

/-- The first push of OP_3DUP. -/
theorem threeDupPushA : PushPart 9472 9530 9572 13358 11810 432#64 128#64 (atStop 14) [(20, third)]
    (fun place _ n => [(8, word n), (26, place), (20, third)])
    (fun place a n b => [(15, b), (11, a), (14, 1#64), (8, word n), (26, place), (20, third)])
    (fun E _ _ v => Reach E 9590 (atEnd v.mem E.vec ++ [(20, third)]) v) :=
  PushPart.code aEnter aTaken aHold (.ofTail aByte aTail fun _ _ => trivial) aBack aTail
    (fun _ _ => trivial) aFull aAfter (by decide) (by simp [saved])

private theorem bEnter : PushEnter 9590 9650 456#64 128#64 atEnd [(20, third)] := by
  push_enter pushSlice pushCode 118 bStubSlice bStubCode 9

private theorem bTaken : ∀ p, TakenCode p (evalEntry + 9650#64) := by
  copy_taken pushSlice pushCode 178 180

private theorem bHold : PushHold 9650 9692 13374 456#64 128#64 [(20, third)]
    (fun place _ n => [(8, word n), (26, place), (20, third)])
    (fun place a n b => [(15, b), (11, a), (14, 1#64), (8, word n), (26, place), (20, third)]) := by
  rv_push_hold pushSlice pushCode 180 1 2

private theorem bByte (place : Word) : ByteSite 13374 9694
    (fun a n b => [(15, b), (11, a), (14, 1#64), (8, word n), (26, place), (20, third)])
    (fun _ n b => [(15, b), (8, word n), (26, place), (20, third)]) := by
  copy_byte bSmallSlice bSmallCode 1

private theorem bBack (place : Word) : BackSite 9692 9694
    (fun _ n => [(8, word n), (26, place), (20, third)])
    (fun _ n b => [(15, b), (8, word n), (26, place), (20, third)]) := by
  copy_back pushSlice pushCode 220 222

private theorem bTail : PushTail 9694 456#64 (fun _ => True)
    (fun place _ n b => [(15, b), (8, word n), (26, place), (20, third)])
    (fun E _ _ v => Reach E 9710 (atEnd v.mem E.vec ++ [(20, third)]) v) := by
  push_tail pushSlice pushCode 222 238

private theorem bFull : PushFull 9590 11896 456#64 atEnd [(20, third)] := by
  push_full pushSlice pushCode 118 bFullSlice bFullCode 2

private theorem bAfter : PushAfter 11896 456#64 [(20, third)]
    (fun E _ _ v => Reach E 9710 (atEnd v.mem E.vec ++ [(20, third)]) v) := by
  push_after bFullSlice bFullCode 20 1 26

/-- The second push of OP_3DUP. -/
theorem threeDupPushB : PushPart 9590 9650 9692 13374 11896 456#64 128#64 atEnd [(20, third)]
    (fun place _ n => [(8, word n), (26, place), (20, third)])
    (fun place a n b => [(15, b), (11, a), (14, 1#64), (8, word n), (26, place), (20, third)])
    (fun E _ _ v => Reach E 9710 (atEnd v.mem E.vec ++ [(20, third)]) v) :=
  PushPart.code bEnter bTaken bHold (.ofTail bByte bTail fun _ _ => trivial) bBack bTail
    (fun _ _ => trivial) bFull bAfter (by decide) (by simp [saved])

end BtcLean.Impl.ISA.RV64.CoreEval
