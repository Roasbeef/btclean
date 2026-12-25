import BtcLean.Impl.ISA.X86.InterpreterTop

/-!
  # Removing the top of the script stack on x86-64

  Checked claims:
  * `Stage.drop`: after the end of the stack has moved back by one header,
    the block of the old top is a temporary block.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs old out : Word} {E : EvalCall}
  {mine temp os : List (Word × Nat)} {k n room cap : Nat} {last : List UInt8}
  {rows : List StackRow} {row : StackRow}

/-- The ranges that change while an element is removed. -/
def dropRanges (E : EvalCall) (os : List (Word × Nat)) : List (Word × Nat) :=
  (E.vec + 8#64, 8) :: spots E.sp os

/-- They lie on the shared stack. -/
theorem dropRanges_inside (fixed : EvalFixed p H lib S base start fs E)
    (fit : ∀ o ∈ os, (o.1 + 65760#64).toNat + o.2 ≤ 67616) :
    ∀ r ∈ dropRanges E os, Part r S :=
  List.forall_mem_cons.mpr ⟨(vecEnd E).trans fixed.inside, fun r mem =>
    (E.slots fit r mem).trans fixed.frame.inside⟩

/-- The end of the stack has moved back by one header. -/
theorem Stage.drop (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k m n old room last out cap (rows ++ [row]) temp)
    (keep : Changes (dropRanges E os) m heap)
    (gap : ∀ o ∈ os, ∀ z ∈ stageSlots, SlotsApart o z)
    (fit : ∀ o ∈ os, (o.1 + 65760#64).toNat + o.2 ≤ 67616)
    (top : readLE heap (E.vec + 8#64) 8 = nextPlace out rows) :
    Stage H S base start E mine k heap n old room last out cap rows (row.blocks ++ temp) := by
  have inS := dropRanges_inside fixed fit
  have inside : ∀ r ∈ dropRanges E os, ∃ q ∈ S ::
      (stageBlocks old room out cap (rows ++ [row]) temp ++ mine), Part r q :=
    fun r mem => ⟨S, List.mem_cons_self, inS r mem⟩
  have keeps : H.Keeps (dropRanges E os) m heap :=
    .changes keep fun r mem => h.work.owned (inside r mem)
  have slots : ∀ r ∈ dropRanges E os, ∀ z ∈ spots E.sp stageSlots, Apart r z :=
    List.forall_mem_cons.mpr ⟨fun z mem => ((fixed.apart.mono
      (E.slots stageSlots_fit z mem)).mono_right (vecEnd E)).symm, spots_apart gap⟩
  have away (r : Word × Nat) (mem : r ∈ dropRanges E os) := h.away (inS r mem)
  have slotOwned : H.Owned m (E.sp + 112#64) 4 := h.work.owned (r := (E.sp + 112#64, 4))
    ⟨S, List.mem_cons_self, fixed.frame.slot 112#64 4 (by decide)⟩
  have cond := (keeps.read slotOwned (Clear.apart (r := (E.sp + 112#64, 4)) fun r mem =>
    slots r mem _ (List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩))).trans
      (h.cells (112#64, 4, 4294967295#64) (by simp [EvalCall.cells]))
  obtain ⟨cells, count, payload⟩ := h.locals fixed keeps
    (fun r mem z mem' => slots r mem z (List.mem_cons_of_mem _ mem')) cond
    fun r mem b mem' => (away r mem).2 b (mem_stageBlocks (List.mem_append_left _ mem'))
  have owned : H.Owned m E.vec 24 :=
    h.work.owned (r := (E.vec, 24)) ⟨S, List.mem_cons_self, fixed.inside⟩
  have clear (o : Word) (i : Nat) (fit' : o.toNat + i ≤ 24)
      (far : Apart (E.vec + 8#64, 8) (E.vec + o, i)) :
      Clear (dropRanges E os) (E.vec + o) i := by
    have part : Part (E.vec + o, i) (E.vec, 24) := Part.at_ (s := (E.vec, 24)) o i fit'
    exact Clear.apart (r := (E.vec + o, i)) (List.forall_mem_cons.mpr
      ⟨far, fun r mem => (fixed.apart.mono (E.slots fit r mem)).mono_right part⟩)
  have sep0 : SlotsApart (8#64, 8) (0#64, 8) := by decide
  have sep16 : SlotsApart (8#64, 8) (16#64, 8) := by decide
  have low := clear 0#64 8 (by decide) sep0.spots
  have high := clear 16#64 8 (by decide) sep16.spots
  rw [BitVec.add_zero] at low
  have older := h.stack.kept keeps (fun b mem => Heap.block_owned (h.work.live b
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ mem)))))
    (fun r mem => (away r mem).1)
    fun r mem b mem' => (away r mem).2 b (mem_stageBlocks (List.mem_append_right _ mem'))
  have order : stageBlocks old room out cap (rows ++ [row]) temp =
      stageBlocks old room out cap rows (row.blocks ++ temp) := by
    simp only [stageBlocks, stackBlocks, rowBlocks_snoc, List.append_assoc]
  obtain ⟨news, trail, own⟩ := h.trail
  refine ⟨cells, count, payload, h.stack.drop
    ((keeps.read (owned.head 8 (by decide)) low).trans h.stack.first) top
    ((keeps.read (owned.field 16 8 (by decide)) high).trans h.stack.stop) fun i lt => ?_,
    fun r mem => h.short r (List.mem_append_left _ mem), order ▸ h.work.changes keep inside, news,
    trail.next keeps ?_, order ▸ own⟩
  · have := older i (by simp; omega)
    rwa [List.getElem_append_left lt] at this
  · exact List.forall_mem_cons.mpr ⟨⟨(E.vec, 24), by simp [EvalCall.ranges], vecEnd E⟩,
      fun r mem => ⟨E.range, by simp [EvalCall.ranges], E.slots fit r mem⟩⟩

end BtcLean.Impl.ISA.X86.Interpreter
