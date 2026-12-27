import BtcLean.Impl.ISA.X86.InterpreterShuffle
import BtcLean.Impl.ISA.X86.InterpreterTwoDupFreeCode
import BtcLean.Impl.ISA.X86.InterpreterTwoDupPushCode
import BtcLean.Impl.ISA.X86.InterpreterTwoDupSaveCode

/-!
  # OP_2DUP on x86-64

  Checked claims:
  * `twoDupRuns`: OP_2DUP has the result of the reference with at most six
    requests for storage. If an element is missing it fails with the
    status 17.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536

/-- The copy of the second element. -/
theorem twoDupSaveLow : SaveSite 384#64 2 2 4015 (fun _ => 22300) (fun _ _ _ => True)
    (fun vec _ _ _ r => r 0 = vec)
    (fun _ => True) :=
  SaveSite.of twoDupFirst twoDupFirstGot twoDupFirstHold twoDupFirstBack twoDupFirstFinish
    (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (by decide) (by decide)

/-- The copy of the top element. -/
theorem twoDupSaveTop : SaveSite 416#64 1 1 22300 (fun _ => 22459) (fun vec _ r => r 0 = vec)
    (fun vec _ _ _ r => r 0 = vec)
    (fun _ => True) :=
  SaveSite.of twoDupSecond twoDupSecondGot twoDupSecondHold twoDupSecondBack twoDupSecondFinish
    (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (by decide) (by decide)

/-- The push of the first vector. -/
theorem twoDupPushLow : PushSite 384#64 (fun _ => 22459) (fun _ => 22637)
    (fun vec _ _ _ r => r 0 = vec) (fun place _ _ r => r 14 = place) :=
  PushSite.of twoDupThird twoDupThirdGot twoDupThirdHold twoDupThirdBack
    twoDupThirdFinish twoDupThirdGrown (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (by decide)

/-- The push of the second vector. -/
theorem twoDupPushTop : PushSite 416#64 (fun _ => 22637) (fun n => if n = 0 then 22846 else 22828)
    (fun _ place _ _ r => r 14 = place) (fun _ t n r => n ≠ 0 → r 3 = t) :=
  PushSite.of twoDupFourth twoDupFourthGot twoDupFourthHold twoDupFourthBack
    twoDupFourthFinish twoDupFourthGrown (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (by decide)

/-- The release of the second vector. -/
theorem twoDupFreeTop : FreeSite 416#64 (fun n => if n = 0 then 22846 else 22828) 22846
    (fun t n r => n ≠ 0 → r 3 = t) :=
  FreeSite.of twoDupSecondFree twoDupSecondFreed (by decide)

/-- The release of the first vector. -/
theorem twoDupFreeLow : FreeSite 384#64 (fun _ => 22846) 638 (fun _ _ _ => True) :=
  FreeSite.of twoDupFirstFree twoDupFirstFreed (by decide)

/-- OP_2DUP. -/
theorem twoDupRuns : StackGrows 6 0x6e := by
  refine StackGrows.shuffle .twoDup 2 twoDupFew twoDupExit (by decide) rfl (fun _ _ _ _ => rfl)
    (fun stack few => ?_) ?_
  · match stack, few with
    | [], _ => rfl
    | [_], _ => rfl
  intro p H lib S base start fs E mine k n old room last out cap front mid u post fixed h site size
    few done
  match mid, size with
  | [a, b], _ => ?_
  have result := done (stackItems (front ++ [a, b, a, b]))
    (by simp [stackItems, Script.Interpreter.shuffle])
  replace h := h.less (k := k + (2 + share (front ++ [a, b]).length)
    + (2 + share (front ++ [a, b]).length) + 2) (by unfold wide; omega)
  have shortA := h.short a (by simp)
  have shortB := h.short b (by simp)
  refine twoDupSaveLow (tail := [b]) fixed h.loaded rfl (by omega) (by simp) site trivial
    trivial fun v t h site r0 => ?_
  refine twoDupSaveTop (front := front ++ [a]) (row := b) (tail := []) fixed (by simpa using h) rfl
    (by simp) (by simp [Spare.header]) site r0 trivial fun v z h site r0 => ?_
  refine twoDupPushLow fixed (h.ready (by simp)) (List.mem_cons_of_mem _ List.mem_cons_self) shortA
    (by simp; omega) site r0 fun v out cap x h site r14 => ?_
  refine twoDupPushTop fixed (h.ready (by simp)) List.mem_cons_self shortB (by simp; omega) site r14
    fun v out cap y h site r3 => ?_
  refine twoDupFreeTop fixed h shortB site r3 fun v h site => ?_
  refine twoDupFreeLow fixed h shortA site trivial fun v h site => ?_
  exact result.going fixed v _ _ _ _ _ _ site (by simp [stackItems]) h.stage

end BtcLean.Impl.ISA.X86.Interpreter
