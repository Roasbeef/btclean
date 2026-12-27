import BtcLean.Impl.ISA.RV64.CoreEvalCount
import BtcLean.Impl.ISA.RV64.CoreEvalOverPushCode
import BtcLean.Impl.ISA.RV64.CoreEvalSave
import BtcLean.Impl.ISA.RV64.CoreEvalShuffle

/-!
  # OP_OVER on RV64

  Checked claims:
  * `overRuns`: OP_OVER has the result of the reference with at most three
    requests for storage. If an element is missing it fails with the
    status 17.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open CoreSha (saved)
open CoreSpend

set_option maxRecDepth 65536

/-- The push of a short vector needs no slot. -/
private theorem spillNone : SpillOnly [(120#64, 16)] [] := by
  constructor
  · simp only [List.forall_mem_singleton]
    decide
  · simp

/-- The slot for the address of the block is free. -/
private theorem spillLong {t : Word} : SpillOnly [(120#64, 8)] [(120#64, 8, t)] := by
  constructor <;> simp only [List.forall_mem_singleton] <;> decide

/-- OP_OVER. -/
theorem overRuns : StackGrows 3 0x78 := by
  refine StackGrows.shuffle .over 2 (pc := 4786) overFew (by decide)
    (by decide +kernel) (fun _ _ _ _ => rfl) (fun stack few => ?_) ?_
  · match stack, few with
    | [], _ => rfl
    | [_], _ => rfl
  intro p H lib S base start cell E mine k n old room last out cap front mid u post _ _ fixed h site
    size few done
  match mid, size with
  | [a, b], _ => ?_
  have result := done (stackItems (front ++ [a, b, a]))
    (by simp [stackItems, Script.Interpreter.shuffle])
  replace h := h.less (k := k + (2 + share (front ++ [a, b]).length) + 1)
    (by unfold wide; omega)
  have shortA := h.short a (by simp)
  have size_ : (front ++ [a, b]).length = front.length + 2 := by simp
  have room_ := fixed.frame.room fixed.ses
  have body := h.body fixed
  have readVec := body.readVec
  have evenVec := fixed.vecEven
  obtain ⟨v, path, same, site⟩ := overStart size_ body site
  refine .code path ?_
  rw [← same] at h
  refine h.loaded.save (slot := 672#64) fixed (.row (row := a) front.length (by simp)) shortA
    (by decide) (by simp) (overSave rfl size_ shortA site) fun v t site h _ => ?_
  have null := (h.vecs ⟨672#64, t, a.bytes⟩ (by simp)).null
  have fits := h.stage.stack.fits
  have pushed_ : ∀ (v : State) (out : Word) (cap : Nat) (x : Word),
      OverFreeing E t a.bytes.length v →
      Loaded H S base start E mine k v.mem n old room last out cap
        (front ++ [a, b] ++ [⟨x, a.bytes.length, a.bytes⟩]) [⟨672#64, t, a.bytes⟩] [] →
      Served p lib post v := by
    intro v out cap x site h
    refine overFree.free overFreed (by decide) (by simp [saved]) fixed h shortA site
      fun v site h => ?_
    exact Checking.counted fixed h.stage site.1 (site.2 (20, third) (by simp))
      (by simpa [stackItems] using result)
  by_cases easy : a.bytes.length ≤ 1 ∨ (front ++ [a, b]).length = cap
  · exact (h.ready (by simp)).push (slot := 672#64) fixed (by simp) shortA (by simp; omega)
      spillNone (overPushFew easy shortA null room_ site) fun v out cap x site h =>
        pushed_ v out cap x site h
  · obtain ⟨many, some⟩ := not_or.mp easy
    exact (h.less (k := k + 1) (by omega)).pushLong (slot := 672#64) fixed (by simp) shortA
      (Nat.lt_of_le_of_ne fits some) (Nat.lt_of_not_le many) spillLong
      (overPushLong (by omega) shortA site) fun v x site h => pushed_ v _ _ x site h

end BtcLean.Impl.ISA.RV64.CoreEval
