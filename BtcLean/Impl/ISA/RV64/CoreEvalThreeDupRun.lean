import BtcLean.Impl.ISA.RV64.CoreEvalCount
import BtcLean.Impl.ISA.RV64.CoreEvalSave
import BtcLean.Impl.ISA.RV64.CoreEvalShuffle
import BtcLean.Impl.ISA.RV64.CoreEvalThreeDupFreeCode
import BtcLean.Impl.ISA.RV64.CoreEvalThreeDupLastCode
import BtcLean.Impl.ISA.RV64.CoreEvalThreeDupPushCode
import BtcLean.Impl.ISA.RV64.CoreEvalThreeDupSaveCode

/-!
  # OP_3DUP on RV64

  Checked claims:
  * `threeDupRuns`: OP_3DUP has the result of the reference with at most nine
    requests for storage. If an element is missing it fails with the
    status 17.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open CoreSha (saved)
open CoreSpend

set_option maxRecDepth 65536

/-- OP_3DUP. -/
theorem threeDupRuns : StackGrows 9 0x6f := by
  refine StackGrows.shuffle .threeDup 3 (pc := 4168) threeDupFew (by decide)
    (by decide +kernel) (fun _ _ _ _ => rfl) (fun stack few => ?_) ?_
  · match stack, few with
    | [], _ => rfl
    | [_], _ => rfl
    | [_, _], _ => rfl
  intro p H lib S base start cell E mine k n old room last out cap front mid u post _ _ fixed h site
    size few done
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
  have size_ : (front ++ [a, b, c]).length = front.length + 3 := by simp
  have room_ := fixed.frame.room fixed.ses
  have body := h.body fixed
  have readVec := body.readVec
  have evenVec := fixed.vecEven
  obtain ⟨v, path, same, site⟩ := threeDupStart size_ body site
  refine .code path ?_
  rw [← same] at h
  refine h.loaded.save (slot := 432#64) fixed (.row (row := a) front.length (by simp)) shortA
    (by decide) (by simp) (threeDupSaveA rfl size_ shortA site) fun v s site h _ => ?_
  simp only [headerAfter] at site
  refine h.save (slot := 456#64) fixed (.row (row := b) (front.length + 1) (by simp)) shortB
    (by decide) (by simp [Spare.header]) (threeDupSaveB rfl size_ shortB site)
    fun v t site h _ => ?_
  simp only [headerAfter] at site
  refine h.save (slot := 480#64) fixed (.row (row := c) (front.length + 2) (by simp)) shortC
    (by decide) (by simp [Spare.header]) (threeDupSaveC rfl size_ shortC site)
    fun v w site h _ => ?_
  refine (h.ready (by simp)).push (slot := 432#64) fixed (by simp) shortA (by simp; omega) spillNext
    (threeDupPushA shortA (h.vecs ⟨432#64, s, a.bytes⟩ (by simp)).null room_ readVec
      evenVec site)
    fun v out cap _ site h => ?_
  refine (h.ready (by simp)).push (slot := 456#64) fixed (by simp) shortB (by simp; omega) spillNext
    (threeDupPushB shortB (h.vecs ⟨456#64, t, b.bytes⟩ (by simp)).null room_ readVec
      evenVec site)
    fun v out cap _ site h => ?_
  refine (h.ready (by simp)).push (slot := 480#64) fixed (by simp) shortC (by simp; omega) spillNext
    (threeDupPushC shortC (h.vecs ⟨480#64, w, c.bytes⟩ (by simp)).null room_ readVec
      evenVec site)
    fun v out cap _ site h => ?_
  refine threeDupFreeC.free .here (by decide) (by simp [saved]) fixed h shortC site
    fun v site h => ?_
  refine threeDupFreeB.free .here (by decide) (by simp [saved]) fixed h shortB site
    fun v site h => ?_
  refine threeDupFreeA.free threeDupFreed (by decide) (by simp [saved]) fixed h shortA site
    fun v site h => ?_
  exact Checking.counted fixed h.stage site.1 (site.2 (20, third) (by simp))
    (by simpa [stackItems] using result)

end BtcLean.Impl.ISA.RV64.CoreEval
