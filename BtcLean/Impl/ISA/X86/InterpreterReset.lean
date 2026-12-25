import BtcLean.Impl.ISA.X86.InterpreterStage

/-!
  # Handlers that write the skip counter again

  Checked claims:
  * Each handler stores the same value in the slot of the skip counter.
    The state of the interpreter survives such a store.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs old out : Word} {E : EvalCall} {k n room cap : Nat}
  {last : List UInt8} {rows : List StackRow} {temp mine : List (Word × Nat)}
  {os : List (Word × Nat)}

/-- Stores in the frame keep the state when the skip counter has its old value at the end. -/
theorem Stage.reset (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (fixed : EvalFixed p H lib S base start fs E) (keep : Changes (spots E.sp os) m heap)
    (gap : ∀ o ∈ os, ∀ z ∈ coreSlots, SlotsApart o z)
    (fit : ∀ o ∈ os, (o.1 + 65760#64).toNat + o.2 ≤ 67616)
    (cond : readLE heap (E.sp + 112#64) 4 = 4294967295#64) :
    Stage H S base start E mine k heap n old room last out cap rows temp := by
  have inner := E.slots fit
  have away (r : Word × Nat) (mem : r ∈ spots E.sp os) :=
    h.away ((inner r mem).trans fixed.frame.inside)
  have keeps : H.Keeps (spots E.sp os) m heap := .changes keep (fixed.frame.owned h.work fit)
  have owned (b : Word × Nat) (mem : b ∈ stageBlocks old room out cap rows temp) :
      H.Owned m b.1 b.2 := Heap.block_owned (h.work.live b (List.mem_append_left _ mem))
  obtain ⟨cells, count, payload⟩ := h.locals fixed keeps (spots_apart gap) cond
    fun r mem b mem' => (away r mem).2 b (mem_stageBlocks (List.mem_append_left _ mem'))
  obtain ⟨news, trail, own⟩ := h.trail
  exact ⟨cells, count, payload,
    h.stack.after keeps (h.work.owned (r := (E.vec, 24)) ⟨S, List.mem_cons_self, fixed.inside⟩)
      (fun b mem => owned b (List.mem_append_right _ (List.mem_append_left _ mem)))
      (fun r mem => fixed.apart.mono (inner r mem)) (fun r mem => (away r mem).1)
      (fun r mem b mem' => (away r mem).2 b (mem_stageBlocks (List.mem_append_right _ mem'))),
    h.short, fixed.frame.changes h.work keep fit, news, trail.next keeps fun r mem =>
      ⟨E.range, List.mem_append_left _ List.mem_cons_self, inner r mem⟩, own⟩

end BtcLean.Impl.ISA.X86.Interpreter
