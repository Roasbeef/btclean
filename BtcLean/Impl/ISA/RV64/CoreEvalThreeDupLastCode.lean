import BtcLean.Impl.ISA.RV64.CoreEvalPushPart

/-!
  # The last push of OP_3DUP on RV64

  Checked claims:
  * `threeDupPushC`: the code pushes the copy of the third element and goes
    on with the release of its vector.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend

set_option maxRecDepth 65536

private def pushRaw := isa_region coreRV64EvalScript 9710 126
private def cStubRaw := isa_region coreRV64EvalScript 11904 8
private def cFullRaw := isa_region coreRV64EvalScript 11910 30
private def cSmallRaw := isa_region coreRV64EvalScript 13634 24
private def cByteRaw := isa_region coreRV64EvalScript 14628 26

private def pushCode := pushRaw.val
private def cStubCode := cStubRaw.val
private def cFullCode := cFullRaw.val
private def cSmallCode := cSmallRaw.val
private def cByteCode := cByteRaw.val

private def pushSlice : Slice := ⟨9710, pushCode, by decide +kernel, _, by decide +kernel,
  pushRaw.property⟩
private def cStubSlice : Slice := ⟨11904, cStubCode, by decide +kernel, _, by decide +kernel,
  cStubRaw.property⟩
private def cFullSlice : Slice := ⟨11910, cFullCode, by decide +kernel, _, by decide +kernel,
  cFullRaw.property⟩
private def cSmallSlice : Slice := ⟨13634, cSmallCode, by decide +kernel, _, by decide +kernel,
  cSmallRaw.property⟩
private def cByteSlice : Slice := ⟨14628, cByteCode, by decide +kernel, _, by decide +kernel,
  cByteRaw.property⟩

private theorem cEnter : PushEnter 9710 9770 480#64 128#64 atEnd [(20, third)] := by
  push_enter pushSlice pushCode 0 cStubSlice cStubCode 9

private theorem cTaken : ∀ p, TakenCode p (evalEntry + 9770#64) := by
  copy_taken pushSlice pushCode 60 62

private theorem cHold : PushHold 9770 9816 13634 480#64 128#64 [(20, third)]
    (fun place a n => [(8, a), (25, word n), (26, place), (20, third)])
    (fun place a n b => [(15, b), (14, 1#64), (8, a), (25, word n), (26, place), (20, third)]) := by
  rv_push_hold pushSlice pushCode 62 1 2

private theorem cFew : PushFew 13634 480#64
    (fun place a n b => [(15, b), (14, 1#64), (8, a), (25, word n), (26, place), (20, third)])
    (Freeing 9832 9846 [(20, third)]) := by
  push_few cSmallSlice cSmallCode 4 cByteSlice cByteCode pushSlice pushCode 120 122

private theorem cTail : PushTail 9816 480#64 (1 < ·)
    (fun place a n b => [(10, b), (8, a), (25, word n), (26, place), (20, third)])
    (Freeing 9832 9846 [(20, third)]) := by
  push_last pushSlice pushCode 106 122

private theorem cFull : PushFull 9710 11930 480#64 atEnd [(20, third)] := by
  push_full pushSlice pushCode 0 cFullSlice cFullCode 2

private theorem cAfter : PushAfter 11930 480#64 [(20, third)]
    (Freeing 9832 9846 [(20, third)]) := by
  push_after_last cFullSlice cFullCode 20

/-- The third push of OP_3DUP. -/
theorem threeDupPushC : PushPart 9710 9770 9816 13634 11930 480#64 128#64 atEnd [(20, third)]
    (fun place a n => [(8, a), (25, word n), (26, place), (20, third)])
    (fun place a n b => [(15, b), (14, 1#64), (8, a), (25, word n), (26, place), (20, third)])
    (Freeing 9832 9846 [(20, third)]) :=
  PushPart.code cEnter cTaken cHold cFew (fun _ => .here) cTail (fun _ => id) cFull cAfter
    (by decide) (by simp [saved])

end BtcLean.Impl.ISA.RV64.CoreEval
