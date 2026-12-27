import BtcLean.Impl.ISA.X86.InterpreterOverPushCode
import BtcLean.Impl.ISA.X86.InterpreterOverSaveCode
import BtcLean.Impl.ISA.X86.InterpreterShuffle

/-!
  # OP_OVER on x86-64

  Checked claims:
  * `overRuns`: OP_OVER has the result of the reference with at most three
    requests for storage. If an element is missing it fails with the
    status 17.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536

/-- The copy of the second element. -/
theorem overSave : SaveSite 768#64 2 2 5858 overReady (fun _ _ _ => True)
    (fun vec place stop n r => r 3 = place ∧ r 14 = word n ∧
      if n = 0 then r 0 = 0 ∧ r 2 = stop else r 0 = vec) (fun _ => True) :=
  SaveSite.of overFirst overFirstGot overFirstHold overFirstBack overFirstFinish
    (fun _ _ _ _ => by simp only [overFirstRegs]; split_ifs <;> rfl)
    (fun _ _ _ _ => by simp only [overFirstRegs]; split_ifs <;> rfl) (by decide) (by decide)

/-- The push of the vector. -/
theorem overPush : PushSite 768#64 overReady (fun n => if n = 0 then 638 else 20098)
    (fun vec place stop n r => r 3 = place ∧ r 14 = word n ∧
      if n = 0 then r 0 = 0 ∧ r 2 = stop else r 0 = vec) (fun _ t n r => n ≠ 0 → r 13 = t) :=
  PushSite.of overSecond overSecondGot overSecondHold overSecondBack overSecondFinish
    overSecondGrown (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (by decide)

/-- The release of the vector. -/
theorem overFree : FreeSite 768#64 (fun n => if n = 0 then 638 else 20098) 638
    (fun t n r => n ≠ 0 → r 13 = t) :=
  FreeSite.of overFirstFree overFirstFreed (by decide)

/-- OP_OVER. -/
theorem overRuns : StackGrows 3 0x78 := by
  refine StackGrows.shuffle .over 2 overFew overExit (by decide) rfl (fun _ _ _ _ => rfl)
    (fun stack few => ?_) ?_
  · match stack, few with
    | [], _ => rfl
    | [_], _ => rfl
  intro p H lib S base start fs E mine k n old room last out cap front mid u post fixed h site size
    few done
  match mid, size with
  | [a, b], _ => ?_
  have result := done (stackItems (front ++ [a, b, a]))
    (by simp [stackItems, Script.Interpreter.shuffle])
  replace h := h.less (k := k + (2 + share (front ++ [a, b]).length) + 1)
    (by unfold wide; omega)
  have shortA := h.short a (by simp)
  refine overSave (tail := [b]) fixed h.loaded rfl (by omega) (by simp) site trivial
    trivial fun v t h site at_ => ?_
  refine overPush fixed (h.ready (by simp)) List.mem_cons_self shortA (by simp; omega) site at_
    fun v out cap x h site r13 => ?_
  refine overFree fixed h shortA site r13 fun v h site => ?_
  exact result.going fixed v _ _ _ _ _ _ site (by simp [stackItems]) h.stage

end BtcLean.Impl.ISA.X86.Interpreter
