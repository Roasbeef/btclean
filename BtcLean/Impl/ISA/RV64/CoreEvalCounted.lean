import BtcLean.Impl.ISA.RV64.CoreEvalStage

/-!
  # A new opcode count

  EvalScript counts every opcode that is not a push. The count is one word of
  the frame.

  Checked claims:
  * A store to this word changes the count and keeps the rest of the state.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {cell old out : Word} {E : EvalCall}
  {mine temp : List (Word × Nat)} {k n c room cap : Nat} {last : List UInt8}
  {rows : List StackRow}

/-- The state after a change of the count. -/
theorem Stage.recount (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (keep : Changes (spots E.sp [(72#64, 8)]) m heap)
    (count : readLE heap (E.sp + 72#64) 8 = word c) :
    Stage H S base start E mine k heap c old room last out cap rows temp := by
  have fit : ∀ o ∈ [((72#64 : Word), 8)], (o.1 + 65776#64).toNat + o.2 ≤ 67520 := by decide
  have inner := E.slots fit
  have away (r : Word × Nat) (mem : r ∈ spots E.sp [(72#64, 8)]) :=
    h.away ((inner r mem).trans fixed.frame.inside)
  have keeps := Heap.Keeps.changes keep (fixed.frame.owned h.work fit)
  have far : ∀ o ∈ [((72#64 : Word), 8)], ∀ z ∈ cellSlots E.cells, SlotsApart o z := by
    simp only [cellSlots, EvalCall.cells, List.map_cons, List.map_nil]
    decide
  have own (b : Word × Nat) (mem : b ∈ stageBlocks old room out cap rows temp) :
      H.Owned m b.1 b.2 := Heap.block_owned (h.work.live b (List.mem_append_left _ mem))
  obtain ⟨news, trail, listed⟩ := h.trail
  refine ⟨h.cells.changes keep (spots_apart far), count,
    h.payload.keeps keeps (h.work.owned (r := (E.sp + 312#64, 24))
      ⟨S, List.mem_cons_self, fixed.frame.slot 312#64 24 (by decide)⟩)
      (fun b mem => own b (List.mem_append_left _ mem))
      (fun r mem => spots_apart (zs := [(312#64, 24)]) (by decide) r mem _ (by simp [spots]))
      (fun r mem b mem' => (away r mem).2 b (List.mem_append_left _ mem')),
    h.stack.after keeps (h.work.owned (r := (E.vec, 24)) ⟨S, List.mem_cons_self, fixed.inside⟩)
      (fun b mem => own b (List.mem_append_right _ (List.mem_append_left _ mem)))
      (fun r mem => fixed.apart.mono (inner r mem)) (fun r mem => (away r mem).1)
      (fun r mem b mem' => (away r mem).2 b (mem_stageBlocks (List.mem_append_right _ mem'))),
    h.even, h.short, fixed.frame.changes h.work keep fit, news,
    trail.next keeps fun q mem => ⟨E.range, by simp [EvalCall.ranges], inner q mem⟩, listed⟩

end BtcLean.Impl.ISA.RV64.CoreEval
