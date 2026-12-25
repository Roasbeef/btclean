import BtcLean.Impl.ISA.X86.InterpreterInlinePop
import BtcLean.Impl.ISA.X86.InterpreterReached
import BtcLean.Impl.ISA.X86.InterpreterShift

/-!
  # Removal of the top element while vectors are in the frame on x86-64

  OP_ROLL copies an element to the frame, moves the headers above it down and
  then removes the last header.

  Checked claims:
  * `Loaded.removed`: the code for a removal leaves the stack with one element
    less. The vectors in the frame stay as they are.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs old out : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k n room cap : Nat} {last : List UInt8} {rows : List StackRow} {row : StackRow}
  {vs : List Spare} {u : State} {post : State → Prop} {Q : State → Prop}

/-- The top element is removed. -/
theorem Loaded.removed (fixed : EvalFixed p H lib S base start fs E)
    (h : Loaded H S base start E mine k u.mem n old room last out cap (rows ++ [row]) vs [])
    (df : u.directionFlag = false)
    (code : Removal p E.sp fs E.vec out (nextPlace out rows) row.ptr row.cap Q u)
    (next : ∀ t, t.directionFlag = false → Q t →
      Loaded H S base start E mine k t.mem n old room last out cap rows vs [] →
      Served p lib post t) : Served p lib post u := by
  obtain ⟨-, t, path, heap, keep, ended, rest⟩ := code
  refine .code path ?_
  have dfT := path.direction.trans df
  have fits := h.stage.stack.fits
  rw [List.length_append, List.length_singleton] at fits
  have held := h.stage.holds row (by simp)
  have dropped : Loaded H S base start E mine k heap n old room last out cap rows vs
      row.blocks := by
    refine h.rehead (os := []) fixed (by omega) (keep.mono fun r mem => List.mem_cons_of_mem _
      (by simpa [spots] using mem)) (by simp) (by simp) (by simp) (fun i lt => ?_)
      (fun row mem => h.stage.holds row (List.mem_append_left _ mem)) ended (by omega)
      (fun row mem => h.stage.short row (List.mem_append_left _ mem)) ?_
    · have header := h.stage.headers (i := i) (by rw [List.length_append]; omega)
      rw [List.getElem_append_left lt] at header
      obtain ⟨awayVec, -⟩ := h.stage.headerAway fixed (i := i) (j := 1) one_pos (by omega)
      rw [Nat.mul_one] at awayVec
      exact header.changes keep (List.forall_mem_singleton.mpr (awayVec.mono (vecEnd E)))
    · simp [rowBlocks]
  by_cases null : row.ptr = 0
  · rw [ite_eq_left null] at rest
    obtain ⟨q, rfl⟩ := rest
    have empty : row.blocks = [] := by
      rw [StackRow.blocks, held.null.mpr null, scriptBlocks_none]
    rw [empty] at dropped
    exact next t dfT q dropped
  · rw [ite_eq_right null] at rest
    obtain ⟨g, back, call, user, block, count, after⟩ := rest
    have some : row.cap ≠ 0 := fun eq => null (held.null.mp eq)
    have small := held.small
    rw [StackRow.blocks, blocks_some some] at dropped
    refine (dropped.calls fixed ((link_changes call).parts (List.forall_mem_singleton.mpr
      ⟨_, List.mem_cons_self, .offsets (by decide)⟩))).destroy fixed call dfT user block count
      (by omega) fun z siteZ _ last => ?_
    obtain ⟨-, x, pathX, q, same⟩ := after z siteZ (fixed.linked.work fixed.ses last.stage.work)
      (last.stage.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])) last.stage.stack.first
      last.stage.stack.last
    exact .code pathX (next x (pathX.direction.trans siteZ.direction) q (same ▸ last))

end BtcLean.Impl.ISA.X86.Interpreter
