import BtcLean.Impl.ISA.RV64.CoreEvalCount
import BtcLean.Impl.ISA.RV64.CoreEvalSave
import BtcLean.Impl.ISA.RV64.CoreEvalShuffle
import BtcLean.Impl.ISA.RV64.CoreEvalTwoRotErase
import BtcLean.Impl.ISA.RV64.CoreEvalTwoRotFreeCode
import BtcLean.Impl.ISA.RV64.CoreEvalTwoRotPushCode
import BtcLean.Impl.ISA.RV64.CoreEvalTwoRotSaveCode

/-!
  # OP_2ROT on RV64

  Checked claims:
  * `twoRotRuns`: OP_2ROT has the result of the reference with at most six
    requests for storage. If an element is missing it fails with the
    status 17.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend

set_option maxRecDepth 65536

/-- OP_2ROT. -/
theorem twoRotRuns : StackGrows 6 0x71 := by
  refine StackGrows.shuffle .twoRot 6 (pc := 4110) twoRotFew (by decide)
    (by decide +kernel) (fun _ _ _ _ => rfl) (fun stack few => ?_) ?_
  · match stack, few with
    | [], _ => rfl
    | [_], _ => rfl
    | [_, _], _ => rfl
    | [_, _, _], _ => rfl
    | [_, _, _, _], _ => rfl
    | [_, _, _, _, _], _ => rfl
  intro p H lib S base start cell E mine k n old room last out cap front mid u post _ _ fixed h site
    size few done
  match mid, size with
  | [a, b, c, d, e, x], _ => ?_
  have result := done (stackItems (front ++ [c, d, e, x, a, b]))
    (by simp [stackItems, Script.Interpreter.shuffle])
  replace h := h.less (k := k + (2 + share (front ++ [a, b, c, d, e, x]).length)
    + (2 + share (front ++ [a, b, c, d, e, x]).length) + 2) (by unfold wide; omega)
  have shortA := h.short a (by simp)
  have shortB := h.short b (by simp)
  have size_ : (front ++ [a, b, c, d, e, x]).length = front.length + 6 := by simp
  have room_ := fixed.frame.room fixed.ses
  have body := h.body fixed
  have readVec := body.readVec
  have evenVec := fixed.vecEven
  obtain ⟨v, path, same, site⟩ := twoRotStart size_ body site
  refine .code path ?_
  rw [← same] at h
  refine h.loaded.save (slot := 552#64) fixed (.row (row := a) front.length (by simp)) shortA
    (by decide) (by simp) (twoRotSaveA rfl size_ shortA site) fun v s site h _ => ?_
  simp only [headerAfter] at site
  refine h.save (slot := 576#64) fixed (.row (row := b) (front.length + 1) (by simp)) shortB
    (by decide) (by simp [Spare.header]) (twoRotSaveB rfl size_ shortB site) fun v t site h _ => ?_
  simp only [twoRotReady] at site
  refine twoRotErase fixed h ?_ fun v h site => ?_
  · simpa [twoRotRegs, word, BitVec.add_assoc, Nat.mul_add, ← X86.Counts.add] using site
  refine (h.ready (by simp)).push (slot := 552#64) fixed (by simp) shortA (by simp; omega) spillSize
    (twoRotPushA shortA (h.vecs ⟨552#64, s, a.bytes⟩ (by simp)).null room_ readVec evenVec site)
    fun v out cap _ site h => ?_
  refine (h.ready (by simp)).push (slot := 576#64) fixed (by simp) shortB (by simp; omega) spillSize
    (twoRotPushB shortB (h.vecs ⟨576#64, t, b.bytes⟩ (by simp)).null room_ readVec evenVec site)
    fun v out cap _ site h => ?_
  refine twoRotFreeB.free .here (by decide) (by simp [saved]) fixed h shortB site
    fun v site h => ?_
  refine twoRotFreeA.free twoRotFreed (by decide) (by simp [saved]) fixed h shortA site
    fun v site h => ?_
  exact Checking.counted fixed h.stage site.1 (site.2 (20, third) (by simp))
    (by simpa [stackItems] using result)

end BtcLean.Impl.ISA.RV64.CoreEval
