import BtcLean.Impl.ISA.X86.InterpreterShuffle
import BtcLean.Impl.ISA.X86.InterpreterTwoOverFreeCode
import BtcLean.Impl.ISA.X86.InterpreterTwoOverPushCode
import BtcLean.Impl.ISA.X86.InterpreterTwoOverSaveCode

/-!
  # OP_2OVER on x86-64

  Checked claims:
  * `twoOverRuns`: OP_2OVER has the result of the reference with at most six
    requests for storage. If an element is missing it fails with the
    status 17.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536

/-- The copy of the fourth element. -/
theorem twoOverSaveLow : SaveSite 544#64 4 4 4179 (fun _ => 15009) (fun _ _ _ => True)
    (fun vec _ _ _ r => r 0 = vec ∧ r 6 = 12297829382473034411#64)
    (fun _ => True) :=
  SaveSite.of twoOverFirst twoOverFirstGot twoOverFirstHold twoOverFirstBack twoOverFirstFinish
    (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (by decide) (by decide)

/-- The copy of the third element. -/
theorem twoOverSaveTop : SaveSite 576#64 3 3 15009 (fun _ => 15218)
    (fun vec _ r => r 0 = vec ∧ r 6 = 12297829382473034411#64) (fun vec _ _ _ r => r 0 = vec)
    (fun _ => True) :=
  SaveSite.of twoOverSecond twoOverSecondGot twoOverSecondHold twoOverSecondBack
    twoOverSecondFinish (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (by decide) (by decide)

/-- The push of the first vector. -/
theorem twoOverPushLow : PushSite 544#64 (fun _ => 15218) (fun _ => 15396)
    (fun vec _ _ _ r => r 0 = vec) (fun place _ _ r => r 14 = place) :=
  PushSite.of twoOverThird twoOverThirdGot twoOverThirdHold twoOverThirdBack
    twoOverThirdFinish twoOverThirdGrown (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (by decide)

/-- The push of the second vector. -/
theorem twoOverPushTop : PushSite 576#64 (fun _ => 15396)
    (fun n => if n = 0 then 15605 else 15587) (fun _ place _ _ r => r 14 = place)
    (fun _ t n r => n ≠ 0 → r 3 = t) :=
  PushSite.of twoOverFourth twoOverFourthGot twoOverFourthHold twoOverFourthBack
    twoOverFourthFinish twoOverFourthGrown (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (by decide)

/-- The release of the second vector. -/
theorem twoOverFreeTop : FreeSite 576#64 (fun n => if n = 0 then 15605 else 15587) 15605
    (fun t n r => n ≠ 0 → r 3 = t) :=
  FreeSite.of twoOverSecondFree twoOverSecondFreed (by decide)

/-- The release of the first vector. -/
theorem twoOverFreeLow : FreeSite 544#64 (fun _ => 15605) 638 (fun _ _ _ => True) :=
  FreeSite.of twoOverFirstFree twoOverFirstFreed (by decide)

/-- OP_2OVER. -/
theorem twoOverRuns : StackGrows 6 0x70 := by
  refine StackGrows.shuffle .twoOver 4 twoOverFew twoOverExit (by decide) rfl (fun _ _ _ _ => rfl)
    (fun stack few => ?_) ?_
  · match stack, few with
    | [], _ => rfl
    | [_], _ => rfl
    | [_, _], _ => rfl
    | [_, _, _], _ => rfl
  intro p H lib S base start fs E mine k n old room last out cap front mid u post fixed h site size
    few done
  match mid, size with
  | [a, b, c, d], _ => ?_
  have result := done (stackItems (front ++ [a, b, c, d, a, b]))
    (by simp [stackItems, Script.Interpreter.shuffle])
  replace h := h.less (k := k + (2 + share (front ++ [a, b, c, d]).length)
    + (2 + share (front ++ [a, b, c, d]).length) + 2) (by unfold wide; omega)
  have shortA := h.short a (by simp)
  have shortB := h.short b (by simp)
  refine twoOverSaveLow (tail := [b, c, d]) fixed h.loaded rfl (by omega) (by simp) site trivial
    trivial fun v t h site r0 => ?_
  refine twoOverSaveTop (front := front ++ [a]) (row := b) (tail := [c, d]) fixed
    (by simpa using h) rfl
    (by simp) (by simp [Spare.header]) site r0 trivial fun v z h site r0 => ?_
  refine twoOverPushLow fixed (h.ready (by simp)) (List.mem_cons_of_mem _ List.mem_cons_self) shortA
    (by simp; omega) site r0 fun v out cap x h site r14 => ?_
  refine twoOverPushTop fixed (h.ready (by simp)) List.mem_cons_self shortB (by simp; omega) site
    r14 fun v out cap y h site r3 => ?_
  refine twoOverFreeTop fixed h shortB site r3 fun v h site => ?_
  refine twoOverFreeLow fixed h shortA site trivial fun v h site => ?_
  exact result.going fixed v _ _ _ _ _ _ site (by simp [stackItems]) h.stage

end BtcLean.Impl.ISA.X86.Interpreter
