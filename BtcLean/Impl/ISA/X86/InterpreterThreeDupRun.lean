import BtcLean.Impl.ISA.X86.InterpreterShuffle
import BtcLean.Impl.ISA.X86.InterpreterThreeDupLastCode
import BtcLean.Impl.ISA.X86.InterpreterThreeDupPushCode
import BtcLean.Impl.ISA.X86.InterpreterThreeDupSaveCode

/-!
  # OP_3DUP on x86-64

  Checked claims:
  * `threeDupRuns`: OP_3DUP has the result of the reference with at most nine
    requests for storage. If an element is missing it fails with the
    status 17.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536

/-- The copy of the third element. -/
theorem threeDupSaveLow : SaveSite 448#64 3 3 4097 (fun _ => 18371) (fun _ _ _ => True)
    (fun vec _ _ _ r => r 0 = vec ∧ r 6 = 12297829382473034411#64)
    (fun _ => True) :=
  SaveSite.of threeDupFirst threeDupFirstGot threeDupFirstHold threeDupFirstBack
    threeDupFirstFinish (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (by decide) (by decide)

/-- The copy of the second element. -/
theorem threeDupSaveMid : SaveSite 480#64 2 2 18371 (fun _ => 18580)
    (fun vec _ r => r 0 = vec ∧ r 6 = 12297829382473034411#64) (fun vec _ _ _ r => r 0 = vec)
    (fun _ => True) :=
  SaveSite.of threeDupSecond threeDupSecondGot threeDupSecondHold threeDupSecondBack
    threeDupSecondFinish (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (by decide) (by decide)

/-- The copy of the top element. -/
theorem threeDupSaveTop : SaveSite 512#64 1 1 18580 (fun _ => 18739) (fun vec _ r => r 0 = vec)
    (fun vec _ _ _ r => r 0 = vec)
    (fun _ => True) :=
  SaveSite.of threeDupThird threeDupThirdGot threeDupThirdHold threeDupThirdBack
    threeDupThirdFinish (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (by decide) (by decide)

/-- The push of the first vector. -/
theorem threeDupPushLow : PushSite 448#64 (fun _ => 18739) (fun _ => 18939)
    (fun vec _ _ _ r => r 0 = vec) (fun place _ _ r => r 15 = place) :=
  PushSite.of threeDupFourth threeDupFourthGot threeDupFourthHold threeDupFourthBack
    threeDupFourthFinish threeDupFourthGrown (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (by decide)

/-- The push of the second vector. -/
theorem threeDupPushMid : PushSite 480#64 (fun _ => 18939) (fun _ => 19142)
    (fun _ place _ _ r => r 15 = place) (fun place _ _ r => r 15 = place) :=
  PushSite.of threeDupFifth threeDupFifthGot threeDupFifthHold threeDupFifthBack
    threeDupFifthFinish threeDupFifthGrown (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (by decide)

/-- The push of the third vector. -/
theorem threeDupPushTop : PushSite 512#64 (fun _ => 19142)
    (fun n => if n = 0 then 19373 else 19355) (fun _ place _ _ r => r 15 = place)
    (fun _ t n r => n ≠ 0 → r 3 = t) :=
  PushSite.of threeDupSixth threeDupSixthGot threeDupSixthHold threeDupSixthBack
    threeDupSixthFinish threeDupSixthGrown (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (by decide)

/-- The release of the third vector. -/
theorem threeDupFreeTop : FreeSite 512#64 (fun n => if n = 0 then 19373 else 19355) 19373
    (fun t n r => n ≠ 0 → r 3 = t) :=
  FreeSite.of threeDupThirdFree threeDupThirdFreed (by decide)

/-- The release of the second vector. -/
theorem threeDupFreeMid : FreeSite 480#64 (fun _ => 19373) 19400 (fun _ _ _ => True) :=
  FreeSite.of threeDupSecondFree threeDupSecondFreed (by decide)

/-- The release of the first vector. -/
theorem threeDupFreeLow : FreeSite 448#64 (fun _ => 19400) 638 (fun _ _ _ => True) :=
  FreeSite.of threeDupFirstFree threeDupFirstFreed (by decide)

/-- OP_3DUP. -/
theorem threeDupRuns : StackGrows 9 0x6f := by
  refine StackGrows.shuffle .threeDup 3 threeDupFew threeDupExit (by decide) rfl
    (fun _ _ _ _ => rfl) (fun stack few => ?_) ?_
  · match stack, few with
    | [], _ => rfl
    | [_], _ => rfl
    | [_, _], _ => rfl
  intro p H lib S base start fs E mine k n old room last out cap front mid u post fixed h site size
    few done
  match mid, size with
  | [a, b, c], _ => ?_
  have result := done (stackItems (front ++ [a, b, c, a, b, c]))
    (by simp [stackItems, Script.Interpreter.shuffle])
  replace h := h.less (k := k + (2 + share (front ++ [a, b, c]).length)
    + (2 + share (front ++ [a, b, c]).length)
    + (2 + share (front ++ [a, b, c]).length) + 3) (by unfold wide; omega)
  have shortA := h.short a (by simp)
  have shortB := h.short b (by simp)
  have shortC := h.short c (by simp)
  refine threeDupSaveLow (tail := [b, c]) fixed h.loaded rfl (by omega) (by simp) site trivial
    trivial fun v t h site r0 => ?_
  refine threeDupSaveMid (front := front ++ [a]) (row := b) (tail := [c]) fixed (by simpa using h)
    rfl (by simp) (by simp [Spare.header]) site r0 trivial fun v z h site r0 => ?_
  refine threeDupSaveTop (front := front ++ [a, b]) (row := c) (tail := []) fixed
    (by simpa using h) rfl (by simp)
      (by simp [Spare.header]) site r0 trivial fun v w h site r0 => ?_
  refine threeDupPushLow fixed (h.ready (by simp)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    List.mem_cons_self)) shortA (by simp; omega) site r0 fun v out cap x h site r15 => ?_
  refine threeDupPushMid fixed (h.ready (by simp)) (List.mem_cons_of_mem _ List.mem_cons_self)
    shortB (by simp; omega) site r15 fun v out cap x h site r15 => ?_
  refine threeDupPushTop fixed (h.ready (by simp)) List.mem_cons_self shortC (by simp; omega) site
    r15 fun v out cap y h site r3 => ?_
  refine threeDupFreeTop fixed h shortC site r3 fun v h site => ?_
  refine threeDupFreeMid fixed h shortB site trivial fun v h site => ?_
  refine threeDupFreeLow fixed h shortA site trivial fun v h site => ?_
  exact result.going fixed v _ _ _ _ _ _ site (by simp [stackItems]) h.stage

end BtcLean.Impl.ISA.X86.Interpreter
