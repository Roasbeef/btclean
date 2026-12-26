import BtcLean.Impl.ISA.X86.InterpreterShuffle
import BtcLean.Impl.ISA.X86.InterpreterTwoRotErase
import BtcLean.Impl.ISA.X86.InterpreterTwoRotFreeCode
import BtcLean.Impl.ISA.X86.InterpreterTwoRotPushCode
import BtcLean.Impl.ISA.X86.InterpreterTwoRotSaveCode

/-!
  # OP_2ROT on x86-64

  Checked claims:
  * `twoRotRuns`: OP_2ROT has the result of the reference with at most six
    requests for storage. If an element is missing it fails with the
    status 17.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536

/-- The copy of the sixth element. -/
theorem twoRotSaveLow : SaveSite 608#64 6 6 5310 (fun _ => 21048) (fun _ _ _ => True)
    (fun vec _ _ _ r => r 0 = vec ∧ r 6 = 12297829382473034411#64)
    (fun _ => True) :=
  SaveSite.of twoRotFirst twoRotFirstGot twoRotFirstHold twoRotFirstBack twoRotFirstFinish
    (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (by decide) (by decide)

/-- The copy of the fifth element. -/
theorem twoRotSaveTop : SaveSite 640#64 5 5 21048 (fun _ => 21261)
    (fun vec _ r => r 0 = vec ∧ r 6 = 12297829382473034411#64)
    (fun vec _ _ _ r => r 0 = vec ∧ r 16 = 0#64 ∧ r 17 = 0#64)
    (fun _ => True) :=
  SaveSite.of twoRotSecond twoRotSecondGot twoRotSecondHold twoRotSecondBack twoRotSecondFinish
    (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (by decide) (by decide)

/-- The push of the first vector. -/
theorem twoRotPushLow : PushSite 608#64 (fun _ => 21416) (fun _ => 21597)
    (fun _ place _ _ r => r 14 = place) (fun place _ _ r => r 14 = place) :=
  PushSite.of twoRotThird twoRotThirdGot twoRotThirdHold twoRotThirdBack
    twoRotThirdFinish twoRotThirdGrown (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (by decide)

/-- The push of the second vector. -/
theorem twoRotPushTop : PushSite 640#64 (fun _ => 21597) (fun n => if n = 0 then 21806 else 21788)
    (fun _ place _ _ r => r 14 = place) (fun _ t n r => n ≠ 0 → r 3 = t) :=
  PushSite.of twoRotFourth twoRotFourthGot twoRotFourthHold twoRotFourthBack
    twoRotFourthFinish twoRotFourthGrown (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (by decide)

/-- The release of the second vector. -/
theorem twoRotFreeTop : FreeSite 640#64 (fun n => if n = 0 then 21806 else 21788) 21806
    (fun t n r => n ≠ 0 → r 3 = t) :=
  FreeSite.of twoRotSecondFree twoRotSecondFreed (by decide)

/-- The release of the first vector. -/
theorem twoRotFreeLow : FreeSite 608#64 (fun _ => 21806) 638 (fun _ _ _ => True) :=
  FreeSite.of twoRotFirstFree twoRotFirstFreed (by decide)

/-- OP_2ROT. -/
theorem twoRotRuns : StackGrows 6 0x71 := by
  refine StackGrows.shuffle .twoRot 6 twoRotFew twoRotExit (by decide) rfl (fun _ _ _ _ => rfl)
    (fun stack few => ?_) ?_
  · match stack, few with
    | [], _ => rfl
    | [_], _ => rfl
    | [_, _], _ => rfl
    | [_, _, _], _ => rfl
    | [_, _, _, _], _ => rfl
    | [_, _, _, _, _], _ => rfl
  intro p H lib S base start fs E mine k n old room last out cap front mid u post fixed h site size
    few done
  match mid, size with
  | [a, b, c, d, e, x], _ => ?_
  have result := done (stackItems (front ++ [c, d, e, x, a, b]))
    (by simp [stackItems, Script.Interpreter.shuffle])
  replace h := h.less (k := k + (2 + share (front ++ [a, b, c, d, e, x]).length)
    + (2 + share (front ++ [a, b, c, d, e, x]).length) + 2) (by unfold wide; omega)
  have shortA := h.short a (by simp)
  have shortB := h.short b (by simp)
  refine twoRotSaveLow (tail := [b, c, d, e, x]) fixed h.loaded rfl (by simp) (by simp) site
    trivial trivial fun v t h site r0 => ?_
  refine twoRotSaveTop (front := front ++ [a]) (row := b) (tail := [c, d, e, x]) fixed
    (by simpa using h) rfl (by simp) (by simp [Spare.header]) site r0 trivial
    fun v z h site r0 => ?_
  refine twoRotErase (front := front) fixed (by simpa using h) site r0.1 r0.2.1 r0.2.2
    fun v h site r14 => ?_
  refine twoRotPushLow fixed (h.ready (by simp)) (List.mem_cons_of_mem _ List.mem_cons_self) shortA
    (by simp; omega) site r14 fun v out cap y h site r14 => ?_
  refine twoRotPushTop fixed (h.ready (by simp)) List.mem_cons_self shortB (by simp; omega) site r14
    fun v out cap z h site r3 => ?_
  refine twoRotFreeTop fixed h shortB site r3 fun v h site => ?_
  refine twoRotFreeLow fixed h shortA site trivial fun v h site => ?_
  exact result.going fixed v _ _ _ _ _ _ site (by simp [stackItems]) h.stage

end BtcLean.Impl.ISA.X86.Interpreter
