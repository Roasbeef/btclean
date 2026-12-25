import BtcLean.Impl.ISA.RV64.CoreEvalPushPart

/-!
  # The copies of OP_2ROT on RV64

  Checked claims:
  * `twoRotFew`: with fewer than six elements the handler fails.
  * `twoRotStart`: otherwise it finds the address of the sixth element from
    the end.
  * `twoRotSaveA` and `twoRotSaveB`: the code copies this element and the
    next one to the frame.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend

set_option maxRecDepth 65536

private def beginRaw := isa_region coreRV64EvalScript 4110 44
private def failRaw := isa_region coreRV64EvalScript 14466 20
private def bodyRaw := isa_region coreRV64EvalScript 6014 150
private def nextRaw := isa_region coreRV64EvalScript 9886 106
private def aStubRaw := isa_region coreRV64EvalScript 11060 8
private def aSmallRaw := isa_region coreRV64EvalScript 12816 20
private def bStubRaw := isa_region coreRV64EvalScript 11072 8
private def bSmallRaw := isa_region coreRV64EvalScript 12906 16

private def beginCode := beginRaw.val
private def failCode := failRaw.val
private def bodyCode := bodyRaw.val
private def nextCode := nextRaw.val
private def aStubCode := aStubRaw.val
private def aSmallCode := aSmallRaw.val
private def bStubCode := bStubRaw.val
private def bSmallCode := bSmallRaw.val

private def beginSlice : Slice := ⟨4110, beginCode, by decide +kernel, _, by decide +kernel,
  beginRaw.property⟩
private def failSlice : Slice := ⟨14466, failCode, by decide +kernel, _, by decide +kernel,
  failRaw.property⟩
private def bodySlice : Slice := ⟨6014, bodyCode, by decide +kernel, _, by decide +kernel,
  bodyRaw.property⟩
private def nextSlice : Slice := ⟨9886, nextCode, by decide +kernel, _, by decide +kernel,
  nextRaw.property⟩
private def aStubSlice : Slice := ⟨11060, aStubCode, by decide +kernel, _, by decide +kernel,
  aStubRaw.property⟩
private def aSmallSlice : Slice := ⟨12816, aSmallCode, by decide +kernel, _, by decide +kernel,
  aSmallRaw.property⟩
private def bStubSlice : Slice := ⟨11072, bStubCode, by decide +kernel, _, by decide +kernel,
  bStubRaw.property⟩
private def bSmallSlice : Slice := ⟨12906, bSmallCode, by decide +kernel, _, by decide +kernel,
  bSmallRaw.property⟩

/-- OP_2ROT finds too few elements. -/
theorem twoRotFew : FewCode 4110 5 := by
  rv_few_code 5 beginSlice beginCode failSlice failCode 2794602

/-- OP_2ROT finds the address of the first element that it copies. -/
theorem twoRotStart : CopyStart 4110 6020 6 := by
  start_code 6 5 beginSlice beginCode 2794602 bodySlice bodyCode 6

/-- The registers before the loop: X8 has the address of the third of six
headers, X25 the same address, and X26 the end of the stack. -/
def twoRotReady (E : EvalCall) (src : Word) (_ : Nat) : State → Prop :=
  Reach E 9990 [(8, src + 24#64), (25, src + 24#64), (26, src + 120#64), (20, third)]

private theorem aEnter : SaveEnter 6020 6066 25 552#64 [(20, third)] := by
  save_enter bodySlice bodyCode 6 aStubSlice aStubCode 552 5

private theorem aTaken : ∀ p, TakenCode p (evalEntry + 6066#64) := by
  copy_taken bodySlice bodyCode 52 54

private theorem aHold : SaveHold 6066 6114 12816 25 552#64 [(20, third)]
    (fun n => [(25, word n), (20, third)])
    (fun a n b => [(15, b), (11, a), (14, 1#64), (25, word n), (20, third)]) := by
  rv_save_hold bodySlice bodyCode 54 2 2

private theorem aByte : ByteSite 12816 6116
    (fun a n b => [(15, b), (11, a), (14, 1#64), (25, word n), (20, third)])
    (fun _ n b => [(15, b), (25, word n), (20, third)]) := by
  copy_byte aSmallSlice aSmallCode 2

private theorem aBack : BackSite 6114 6116 (fun _ n => [(25, word n), (20, third)])
    (fun _ n b => [(15, b), (25, word n), (20, third)]) := by
  copy_back bodySlice bodyCode 100 102

private theorem aTail : SaveTail 6116 6 552#64 (fun _ => True)
    (fun _ n b => [(15, b), (25, word n), (20, third)])
    (fun E src _ => Reach E 9892 [(8, src + 24#64), (20, third)]) := by
  copy_next 6 5 bodySlice bodyCode 102 nextSlice nextCode 6

/-- The first copy of OP_2ROT. -/
theorem twoRotSaveA : SavePart 6020 6066 6114 12816 25 6 552#64 [(20, third)]
    (fun n => [(25, word n), (20, third)])
    (fun a n b => [(15, b), (11, a), (14, 1#64), (25, word n), (20, third)])
    (fun E src _ => Reach E 9892 [(8, src + 24#64), (20, third)]) :=
  SaveSite.same aEnter aTaken aHold aByte aBack aTail (by decide) (by decide)
    (by simp [saved])

private theorem bEnter : SaveEnter 9892 9930 25 576#64 [(20, third)] := by
  save_enter nextSlice nextCode 6 bStubSlice bStubCode 576 4

private theorem bTaken : ∀ p, TakenCode p (evalEntry + 9930#64) := by
  copy_taken nextSlice nextCode 44 46

private theorem bHold : SaveHold 9930 9970 12906 25 576#64 [(20, third)]
    (fun n => [(8, word n), (20, third)])
    (fun a n b => [(15, b), (11, a), (14, 1#64), (8, word n), (20, third)]) := by
  rv_save_hold nextSlice nextCode 46 1 2

private theorem bByte : ByteSite 12906 9972
    (fun a n b => [(15, b), (11, a), (14, 1#64), (8, word n), (20, third)])
    (fun _ n b => [(15, b), (8, word n), (20, third)]) := by
  copy_byte bSmallSlice bSmallCode 1

private theorem bBack : BackSite 9970 9972 (fun _ n => [(8, word n), (20, third)])
    (fun _ n b => [(15, b), (8, word n), (20, third)]) := by
  copy_back nextSlice nextCode 84 86

private theorem bTail : SaveTail 9972 5 576#64 (fun _ => True)
    (fun _ n b => [(15, b), (8, word n), (20, third)])
    twoRotReady := by
  intro p E out src ptr b count total cap len t at_ size short _ body ready
  subst size
  obtain ⟨pc, r, m⟩ := t
  obtain ⟨⟨pcE, hold⟩, regs⟩ := ready
  dsimp only at *
  subst pcE
  simp only [Regs, List.forall_mem_cons] at regs
  obtain ⟨r2, -, -, r9, -⟩ := hold.all
  have room := body.room
  have last := body.last
  have v8 := field_access body.readVec body.evenVec 8#64 8 (by decide) (by decide)
  have front := end_of (k := 5) at_
  have back : src + (120#64 + 18446744073709551520#64) = src + 24#64 := by
    simp only [BitVec.reduceAdd]
  simp only [word, Nat.reduceMul] at front
  rw [front] at last
  refine enterSlice nextSlice nextCode 86 body.linked rfl (by decide) fun code ex => ?_
  rv_steps 2 code ex room [r2, r9, last, regs, back] 104
  exact ⟨_, .refl, by rv_norm [BitVec.add_zero], ⟨by dsimp only; decide,
    hold.keep (by simp [evalKept, put_apply])⟩, by simp [Regs, put_apply, regs]⟩

/-- The second copy of OP_2ROT. -/
theorem twoRotSaveB : SavePart 9892 9930 9970 12906 25 5 576#64 [(20, third)]
    (fun n => [(8, word n), (20, third)])
    (fun a n b => [(15, b), (11, a), (14, 1#64), (8, word n), (20, third)])
    twoRotReady :=
  SaveSite.same bEnter bTaken bHold bByte bBack bTail (by decide) (by decide)
    (by simp [saved])

end BtcLean.Impl.ISA.RV64.CoreEval
