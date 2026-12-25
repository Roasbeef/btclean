import BtcLean.Impl.ISA.RV64.CoreEvalPushPart

/-!
  # The two pushes of OP_2OVER on RV64

  Checked claims:
  * `twoOverPushA` and `twoOverPushB`: the code pushes the copies of the two
    elements. The second push goes on with the release of its vector.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend

set_option maxRecDepth 65536

private def pushRaw := isa_region coreRV64EvalScript 8990 256
private def aStubRaw := isa_region coreRV64EvalScript 11754 8
private def aFullRaw := isa_region coreRV64EvalScript 11760 24
private def aSmallRaw := isa_region coreRV64EvalScript 13310 20
private def bStubRaw := isa_region coreRV64EvalScript 11748 8
private def bFullRaw := isa_region coreRV64EvalScript 11940 30
private def bSmallRaw := isa_region coreRV64EvalScript 13566 24
private def bByteRaw := isa_region coreRV64EvalScript 14316 26

private def pushCode := pushRaw.val
private def aStubCode := aStubRaw.val
private def aFullCode := aFullRaw.val
private def aSmallCode := aSmallRaw.val
private def bStubCode := bStubRaw.val
private def bFullCode := bFullRaw.val
private def bSmallCode := bSmallRaw.val
private def bByteCode := bByteRaw.val

private def pushSlice : Slice := ⟨8990, pushCode, by decide +kernel, _, by decide +kernel,
  pushRaw.property⟩
private def aStubSlice : Slice := ⟨11754, aStubCode, by decide +kernel, _, by decide +kernel,
  aStubRaw.property⟩
private def aFullSlice : Slice := ⟨11760, aFullCode, by decide +kernel, _, by decide +kernel,
  aFullRaw.property⟩
private def aSmallSlice : Slice := ⟨13310, aSmallCode, by decide +kernel, _, by decide +kernel,
  aSmallRaw.property⟩
private def bStubSlice : Slice := ⟨11748, bStubCode, by decide +kernel, _, by decide +kernel,
  bStubRaw.property⟩
private def bFullSlice : Slice := ⟨11940, bFullCode, by decide +kernel, _, by decide +kernel,
  bFullRaw.property⟩
private def bSmallSlice : Slice := ⟨13566, bSmallCode, by decide +kernel, _, by decide +kernel,
  bSmallRaw.property⟩
private def bByteSlice : Slice := ⟨14316, bByteCode, by decide +kernel, _, by decide +kernel,
  bByteRaw.property⟩

private theorem aEnter : PushEnter 8990 9046 504#64 120#64 (atStop 14) [(20, third)] := by
  push_enter pushSlice pushCode 0 aStubSlice aStubCode 8

private theorem aTaken : ∀ p, TakenCode p (evalEntry + 9046#64) := by
  copy_taken pushSlice pushCode 56 58

private theorem aHold : PushHold 9046 9094 13310 504#64 120#64 [(20, third)]
    (fun place _ n => [(8, word n), (26, place), (20, third)])
    (fun place a n b => [(15, b), (11, a), (14, 1#64), (8, word n), (26, place), (20, third)]) := by
  rv_push_hold pushSlice pushCode 58 2 2

private theorem aByte (place : Word) : ByteSite 13310 9096
    (fun a n b => [(15, b), (11, a), (14, 1#64), (8, word n), (26, place), (20, third)])
    (fun _ n b => [(15, b), (8, word n), (26, place), (20, third)]) := by
  copy_byte aSmallSlice aSmallCode 2

private theorem aBack (place : Word) : BackSite 9094 9096
    (fun _ n => [(8, word n), (26, place), (20, third)])
    (fun _ n b => [(15, b), (8, word n), (26, place), (20, third)]) := by
  copy_back pushSlice pushCode 104 106

private theorem aTail : PushTail 9096 504#64 (fun _ => True)
    (fun place _ n b => [(15, b), (8, word n), (26, place), (20, third)])
    (fun E _ _ v => Reach E 9112 (atEnd v.mem E.vec ++ [(20, third)]) v) := by
  push_tail pushSlice pushCode 106 122

private theorem aFull : PushFull 8990 11776 504#64 (atStop 14) [(20, third)] := by
  push_full pushSlice pushCode 0 aFullSlice aFullCode 1

private theorem aAfter : PushAfter 11776 504#64 [(20, third)]
    (fun E _ _ v => Reach E 9112 (atEnd v.mem E.vec ++ [(20, third)]) v) := by
  push_after aFullSlice aFullCode 16 1 22

/-- The first push of OP_2OVER. -/
theorem twoOverPushA : PushPart 8990 9046 9094 13310 11776 504#64 120#64 (atStop 14) [(20, third)]
    (fun place _ n => [(8, word n), (26, place), (20, third)])
    (fun place a n b => [(15, b), (11, a), (14, 1#64), (8, word n), (26, place), (20, third)])
    (fun E _ _ v => Reach E 9112 (atEnd v.mem E.vec ++ [(20, third)]) v) :=
  PushPart.code aEnter aTaken aHold (.ofTail aByte aTail fun _ _ => trivial) aBack aTail
    (fun _ _ => trivial) aFull aAfter (by decide) (by simp [saved])

private theorem bEnter : PushEnter 9112 9172 528#64 120#64 atEnd [(20, third)] := by
  push_enter pushSlice pushCode 122 bStubSlice bStubCode 8

private theorem bTaken : ∀ p, TakenCode p (evalEntry + 9172#64) := by
  copy_taken pushSlice pushCode 182 184

private theorem bHold : PushHold 9172 9226 13566 528#64 120#64 [(20, third)]
    (fun place a n => [(8, a), (25, word n), (26, place), (20, third)])
    (fun place a n b => [(15, b), (14, 1#64), (8, a), (25, word n), (26, place), (20, third)]) := by
  rv_push_hold pushSlice pushCode 184 2 2

private theorem bFew : PushFew 13566 528#64
    (fun place a n b => [(15, b), (14, 1#64), (8, a), (25, word n), (26, place), (20, third)])
    (Freeing 9242 9258 [(20, third)]) := by
  push_few bSmallSlice bSmallCode 5 bByteSlice bByteCode pushSlice pushCode 250 252

private theorem bTail : PushTail 9226 528#64 (1 < ·)
    (fun place a n b => [(10, b), (8, a), (25, word n), (26, place), (20, third)])
    (Freeing 9242 9258 [(20, third)]) := by
  push_last pushSlice pushCode 236 252

private theorem bFull : PushFull 9112 11956 528#64 atEnd [(20, third)] := by
  push_full pushSlice pushCode 122 bFullSlice bFullCode 1

private theorem bAfter : PushAfter 11956 528#64 [(20, third)]
    (Freeing 9242 9258 [(20, third)]) := by
  push_after_last bFullSlice bFullCode 16

/-- The second push of OP_2OVER. -/
theorem twoOverPushB : PushPart 9112 9172 9226 13566 11956 528#64 120#64 atEnd [(20, third)]
    (fun place a n => [(8, a), (25, word n), (26, place), (20, third)])
    (fun place a n b => [(15, b), (14, 1#64), (8, a), (25, word n), (26, place), (20, third)])
    (Freeing 9242 9258 [(20, third)]) :=
  PushPart.code bEnter bTaken bHold bFew (fun _ => .here) bTail (fun _ => id) bFull bAfter
    (by decide) (by simp [saved])

end BtcLean.Impl.ISA.RV64.CoreEval
