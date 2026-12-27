import BtcLean.Impl.ISA.RV64.CoreEvalDupCopy
import BtcLean.Impl.ISA.RV64.CoreEvalRelease
import BtcLean.Impl.ISA.RV64.CoreEvalShort
import BtcLean.Impl.ISA.RV64.CoreEvalStackOpcode

/-!
  # DUP on RV64

  Checked claims:
  * `Item.stop`: the insertion does not change the end of the block of the
    vector that it copies.
  * `dupRuns`: DUP has the result of the reference on every stack that
    passed the size check.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {cell old out item t : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k n c room cap : Nat} {last bytes : List UInt8}
  {rows : List StackRow} {row : StackRow} {u : State} {post : State → Prop}

/-- The end of the block of the copied vector stays. -/
theorem Item.stop (h : Item p H S E m out cap item t c bytes)
    (keep : H.Keeps (appendRanges E out cap []) m heap) :
    readLE heap (item + 16#64) 8 = t + word c := by
  have clear : Clear (appendRanges E out cap []) item 24 := Clear.apart (r := (item, 24)) (by
    simpa [appendRanges, StackBlock.spots] using h.headerClear)
  exact (keep.read (h.headerOwned.field 16 8 (by decide)) (clear.field 16 8 (by decide))).trans
    h.source.stop

/-- The DUP handler from its first instruction to the end of the opcode. -/
theorem dupOpcode (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine (k + 1 + growth (rows ++ [row]).length cap + 1) u.mem n old
      room last out cap (rows ++ [row]) [])
    (few : (rows ++ [row]).length ≤ 4000000) (site : EvalSite E (evalEntry + 4600) u)
    (next : Going p H lib post S base start E mine k n
      (row.bytes :: stackItems (rows ++ [row]))) : Served p lib post u := by
  have short := h.short row (by simp)
  refine dupCopy fixed h site fun v t siteV vector stage => ?_
  have source := stage.slotItem fixed vector (by decide) (by decide) (by decide)
    fun b mem => List.mem_append_right _ mem
  refine stage.append (os := []) (spill := []) fixed source short
    (few.trans (by decide)) ⟨by simp, by simp⟩
    (dupAppend short vector.null (fixed.frame.room fixed.ses) siteV)
    fun w array more a done keep stageW => ?_
  exact Stage.release (slot := 648) (back := evalEntry + 4782) fixed (by simp [releasePlaces])
    stageW short (source.stop keep) done stackItems_snoc next

/-- OP_DUP. -/
theorem dupRuns : StackGrows 3 0x76 := by
  intro p H lib S base start cell E table tx cache ctx c encode pair mine k old room data out cap
    rows next s u post around at_ _ done
  have h := at_.stage
  have site : EvalSite E (evalEntry + 4600) u := at_.site
  have few := at_.few
  change StackHandled p H lib post S base start E mine k
    (Script.Interpreter.applyShuffle .dup s) at done
  unfold Script.Interpreter.applyShuffle at done
  rw [← at_.items] at done
  rcases List.eq_nil_or_concat' rows with rfl | ⟨front, row, rfl⟩
  · exact missingOne (o := 4600) around.fixed h (by decide) site done
  · rw [stackItems_snoc] at done
    refine dupOpcode around.fixed
      (h.less (k := k + 1 + growth (front ++ [row]).length cap + 1)
        (by have := growth_wide (front ++ [row]).length cap; omega)) few site ?_
    rw [stackItems_snoc]
    exact Checking.going around.fixed done

end BtcLean.Impl.ISA.RV64.CoreEval
