import BtcLean.Impl.ISA.RV64.CoreEvalPushPart

/-!
  # The two pushes of OP_2ROT on RV64

  Checked claims:
  * `twoRotPushA` and `twoRotPushB`: the code pushes the copies of the two
    elements. The second push goes on with the release of its vector.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend

set_option maxRecDepth 65536

private def pushRaw := isa_region coreRV64EvalScript 10094 246
private def aStubRaw := isa_region coreRV64EvalScript 11696 8
private def aFullRaw := isa_region coreRV64EvalScript 11700 24
private def aSmallRaw := isa_region coreRV64EvalScript 13398 16
private def bStubRaw := isa_region coreRV64EvalScript 11692 8
private def bFullRaw := isa_region coreRV64EvalScript 11844 28
private def bSmallRaw := isa_region coreRV64EvalScript 13464 24
private def bByteRaw := isa_region coreRV64EvalScript 14546 26

private def pushCode := pushRaw.val
private def aStubCode := aStubRaw.val
private def aFullCode := aFullRaw.val
private def aSmallCode := aSmallRaw.val
private def bStubCode := bStubRaw.val
private def bFullCode := bFullRaw.val
private def bSmallCode := bSmallRaw.val
private def bByteCode := bByteRaw.val

private def pushSlice : Slice := ⟨10094, pushCode, by decide +kernel, _, by decide +kernel,
  pushRaw.property⟩
private def aStubSlice : Slice := ⟨11696, aStubCode, by decide +kernel, _, by decide +kernel,
  aStubRaw.property⟩
private def aFullSlice : Slice := ⟨11700, aFullCode, by decide +kernel, _, by decide +kernel,
  aFullRaw.property⟩
private def aSmallSlice : Slice := ⟨13398, aSmallCode, by decide +kernel, _, by decide +kernel,
  aSmallRaw.property⟩
private def bStubSlice : Slice := ⟨11692, bStubCode, by decide +kernel, _, by decide +kernel,
  bStubRaw.property⟩
private def bFullSlice : Slice := ⟨11844, bFullCode, by decide +kernel, _, by decide +kernel,
  bFullRaw.property⟩
private def bSmallSlice : Slice := ⟨13464, bSmallCode, by decide +kernel, _, by decide +kernel,
  bSmallRaw.property⟩
private def bByteSlice : Slice := ⟨14546, bByteCode, by decide +kernel, _, by decide +kernel,
  bByteRaw.property⟩

private theorem aEnter : PushEnter 10094 10150 552#64 120#64 atEnd [(20, third)] := by
  push_enter pushSlice pushCode 0 aStubSlice aStubCode 8

private theorem aTaken : ∀ p, TakenCode p (evalEntry + 10150#64) := by
  copy_taken pushSlice pushCode 56 58

private theorem aHold : PushHold 10150 10196 13398 552#64 120#64 [(20, third)]
    (fun place _ n => [(8, word n), (26, place), (20, third)])
    (fun place a n b => [(15, b), (11, a), (14, 1#64), (8, word n), (26, place), (20, third)]) := by
  rv_push_hold pushSlice pushCode 58 1 2

private theorem aByte (place : Word) : ByteSite 13398 10198
    (fun a n b => [(15, b), (11, a), (14, 1#64), (8, word n), (26, place), (20, third)])
    (fun _ n b => [(15, b), (8, word n), (26, place), (20, third)]) := by
  copy_byte aSmallSlice aSmallCode 1

private theorem aBack (place : Word) : BackSite 10196 10198
    (fun _ n => [(8, word n), (26, place), (20, third)])
    (fun _ n b => [(15, b), (8, word n), (26, place), (20, third)]) := by
  copy_back pushSlice pushCode 102 104

private theorem aTail : PushTail 10198 552#64 (fun _ => True)
    (fun place _ n b => [(15, b), (8, word n), (26, place), (20, third)])
    (fun E _ _ v => Reach E 10214 (atEnd v.mem E.vec ++ [(20, third)]) v) := by
  push_tail pushSlice pushCode 104 120

private theorem aFull : PushFull 10094 11716 552#64 atEnd [(20, third)] := by
  push_full pushSlice pushCode 0 aFullSlice aFullCode 1

private theorem aAfter : PushAfter 11716 552#64 [(20, third)]
    (fun E _ _ v => Reach E 10214 (atEnd v.mem E.vec ++ [(20, third)]) v) := by
  push_after aFullSlice aFullCode 16 1 22

/-- The first push of OP_2ROT. -/
theorem twoRotPushA : PushPart 10094 10150 10196 13398 11716 552#64 120#64 atEnd [(20, third)]
    (fun place _ n => [(8, word n), (26, place), (20, third)])
    (fun place a n b => [(15, b), (11, a), (14, 1#64), (8, word n), (26, place), (20, third)])
    (fun E _ _ v => Reach E 10214 (atEnd v.mem E.vec ++ [(20, third)]) v) :=
  PushPart.code aEnter aTaken aHold (.ofTail aByte aTail fun _ _ => trivial) aBack aTail
    (fun _ _ => trivial) aFull aAfter (by decide) (by simp [saved])

private theorem bEnter : PushEnter 10214 10270 576#64 120#64 atEnd [(20, third)] := by
  push_enter pushSlice pushCode 120 bStubSlice bStubCode 8

private theorem bTaken : ∀ p, TakenCode p (evalEntry + 10270#64) := by
  copy_taken pushSlice pushCode 176 178

private theorem bHold : PushHold 10270 10320 13464 576#64 120#64 [(20, third)]
    (fun place a n => [(8, a), (25, word n), (26, place), (20, third)])
    (fun place a n b => [(15, b), (14, 1#64), (8, a), (25, word n), (26, place), (20, third)]) := by
  rv_push_hold pushSlice pushCode 178 1 2

private theorem bFew : PushFew 13464 576#64
    (fun place a n b => [(15, b), (14, 1#64), (8, a), (25, word n), (26, place), (20, third)])
    (Freeing 10336 10352 [(20, third)]) := by
  push_few bSmallSlice bSmallCode 4 bByteSlice bByteCode pushSlice pushCode 240 242

private theorem bTail : PushTail 10320 576#64 (1 < ·)
    (fun place a n b => [(10, b), (8, a), (25, word n), (26, place), (20, third)])
    (Freeing 10336 10352 [(20, third)]) := by
  push_last pushSlice pushCode 226 242

private theorem bFull : PushFull 10214 11860 576#64 atEnd [(20, third)] := by
  push_full pushSlice pushCode 120 bFullSlice bFullCode 1

private theorem bAfter : PushAfter 11860 576#64 [(20, third)]
    (Freeing 10336 10352 [(20, third)]) := by
  push_after_last bFullSlice bFullCode 16

/-- The second push of OP_2ROT. -/
theorem twoRotPushB : PushPart 10214 10270 10320 13464 11860 576#64 120#64 atEnd [(20, third)]
    (fun place a n => [(8, a), (25, word n), (26, place), (20, third)])
    (fun place a n b => [(15, b), (14, 1#64), (8, a), (25, word n), (26, place), (20, third)])
    (Freeing 10336 10352 [(20, third)]) :=
  PushPart.code bEnter bTaken bHold bFew (fun _ => .here) bTail (fun _ => id) bFull bAfter
    (by decide) (by simp [saved])

end BtcLean.Impl.ISA.RV64.CoreEval
