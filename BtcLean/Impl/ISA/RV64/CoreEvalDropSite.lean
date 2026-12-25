import BtcLean.Impl.ISA.RV64.CoreEvalPopped
import BtcLean.Impl.ISA.RV64.CoreEvalShift

/-!
  # The removal of the top element while the frame holds vectors on RV64

  Checked claims:
  * `Loaded.removed`: the block of the element is released, and the vectors in
    the frame stay as they are.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {cell old out back : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k n room cap : Nat} {last : List UInt8} {rows : List StackRow} {row : StackRow}
  {vs : List Spare} {vals : List (Nat × Word)} {u : State} {post Q : State → Prop}

/-- The top element is removed. An element with a block needs a release. The
registers `vals` keep their values. -/
theorem Loaded.removed (fixed : EvalFixed p H lib S base start cell E)
    (h : Loaded H S base start E mine k u.mem n old room last out cap (rows ++ [row]) vs [])
    (even : back.toNat % 2 = 0) (held : ∀ v ∈ vals, v.1 ∈ saved)
    (run : CheckedArrives p u fun t =>
      t.mem = storeLE 8 u.mem (E.vec + 8#64) (nextPlace out rows) ∧ EvalHold E t.regs ∧
      Regs vals t.regs ∧
      if row.ptr = 0 then Q t
      else t.pc = (HeapService.delete).base ∧ t.regs 1 = back ∧ t.regs 10 = row.ptr ∧
        t.regs 11 = word row.cap)
    (none : ∀ t, Q t → EvalHold E t.regs → Regs vals t.regs →
      Loaded H S base start E mine k t.mem n old room last out cap rows vs [] →
      Served p lib post t)
    (some : ∀ t, t.pc = back → EvalHold E t.regs → Regs vals t.regs →
      Loaded H S base start E mine k t.mem n old room last out cap rows vs [] →
      Served p lib post t) : Served p lib post u := by
  obtain ⟨t, path, memT, hold, regs, rest⟩ := run
  refine .code path ?_
  have fits := h.stage.stack.fits
  rw [List.length_append, List.length_singleton] at fits
  have kept := h.stage.holds row (by simp)
  have dropped : Loaded H S base start E mine k t.mem n old room last out cap rows vs
      row.blocks := by
    rw [memT]
    refine h.rehead (os := []) fixed (by omega) (.store (List.mem_cons_of_mem _ List.mem_cons_self)
      (off := 0) (by decide) (by simp) _ _) (by simp) (by simp) (by simp) (fun i lt => ?_)
      (fun row mem => h.stage.holds row (List.mem_append_left _ mem))
      (X86.StackReads.eight _ _ _) (by omega)
      (fun row mem => h.stage.short row (List.mem_append_left _ mem)) ?_
    · have header := h.stage.headers (i := i) (by rw [List.length_append]; omega)
      rw [List.getElem_append_left lt] at header
      obtain ⟨awayVec, -⟩ := h.stage.headerAway fixed (i := i) (j := 1) one_pos (by omega)
      rw [Nat.mul_one] at awayVec
      exact header.changes storeLE_changes
        (List.forall_mem_singleton.mpr (awayVec.mono (vecEnd E)))
    · simp [rowBlocks]
  by_cases null : row.ptr = 0
  · rw [ite_eq_left null] at rest
    have empty : row.blocks = [] := by
      rw [StackRow.blocks, kept.null.mpr null, scriptBlocks_none]
    rw [empty] at dropped
    exact none t rest hold regs dropped
  · rw [ite_eq_right null] at rest
    obtain ⟨pc, link, block, count⟩ := rest
    have full : row.cap ≠ 0 := fun eq => null (kept.null.mp eq)
    have small := kept.small
    rw [StackRow.blocks, blocks_some full] at dropped
    exact dropped.destroy fixed ⟨pc, rfl, link, hold.all.1, fun _ _ => rfl⟩ even block count
      (by omega) fun z siteZ _ last =>
        some z siteZ.pc (hold.back siteZ) (regs.back siteZ held) last

end BtcLean.Impl.ISA.RV64.CoreEval
