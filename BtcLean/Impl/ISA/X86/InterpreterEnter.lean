import BtcLean.Impl.ISA.X86.InterpreterEntry
import BtcLean.Impl.ISA.X86.InterpreterStage

/-!
  # The state at the first token

  After the prologue the loop state holds with an empty payload, no counted
  opcode and the caller's script stack.

  Checked claims:
  * Every condition of the loop state follows from the conditions of the call.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base heap : Memory} {fs exec out : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k cap : Nat} {rows : List StackRow} {u : State}

/-- The prologue keeps the script stack and the storage. -/
theorem EvalEntry.holds (entry : EvalEntry p H S base fs E exec out cap rows mine k u)
    (fixed : EvalFixed p H lib S base u.mem fs E) (keep : Changes (entryRanges E exec) u.mem heap) :
    StackVector heap E.vec out cap rows ∧
      HeapWork H S base heap (stackBlocks out cap rows ++ mine) k ∧
      HeapTrail H E.ranges u.mem heap (stackBlocks out cap rows) := by
  have frame : Part (E.sp + 0#64, 1856) E.range := E.slot 0#64 1856 (by decide)
  have insideS : ∀ r ∈ entryRanges E exec, Part r S := by
    simp only [entryRanges, spots, List.map_cons, List.map_nil, List.forall_mem_cons,
      List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨fixed.errInside, entry.execInside, frame.trans fixed.frame.inside⟩
  have owned : ∀ r ∈ entryRanges E exec, H.Owned u.mem r.1 r.2 := fun r mem =>
    entry.work.owned ⟨S, List.mem_cons_self, insideS r mem⟩
  have away (r : Word × Nat) (mem : r ∈ entryRanges E exec) (b : Word × Nat)
      (own : b ∈ stackBlocks out cap rows) : Apart r b :=
    ((entry.work.away b (List.mem_append_left _ own)).mono_right (insideS r mem)).symm
  have vec : ∀ r ∈ entryRanges E exec, Apart r (E.vec, 24) := by
    simp only [entryRanges, spots, List.map_cons, List.map_nil, List.forall_mem_cons,
      List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨fixed.errVec.symm, entry.execVec, fixed.apart.mono frame⟩
  refine ⟨entry.stack.after (.changes keep owned)
      (entry.work.owned (r := (E.vec, 24)) ⟨S, List.mem_cons_self, fixed.inside⟩)
      (fun b mem => Heap.block_owned (entry.work.live b (List.mem_append_left _ mem))) vec
      (fun r mem => entry.stack.apartFront (away r mem))
      (fun r mem b own => away r mem b (List.mem_append_right _ own)),
    entry.work.changes keep fun r mem => ⟨S, List.mem_cons_self, insideS r mem⟩, ?_⟩
  have trail := HeapTrail.start (H := H) (rs := E.ranges) (m := u.mem) |>.changes keep owned (by
    simp only [entryRanges, spots, List.map_cons, List.map_nil, List.forall_mem_cons,
      List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨⟨_, by simp [EvalCall.ranges], .refl⟩, ⟨(exec, 40), by
      simp [EvalCall.ranges, entry.blocks _ List.mem_cons_self], .refl⟩,
      ⟨E.range, by simp [EvalCall.ranges], frame⟩⟩)
  simpa using trail.listed (more := stackBlocks out cap rows) fun b mem => by
    simp [EvalCall.ranges, entry.blocks b (List.mem_cons_of_mem _ mem)]

/-- The loop state after the prologue. -/
theorem EvalEntry.stage (entry : EvalEntry p H S base fs E exec out cap rows mine k u)
    (fixed : EvalFixed p H lib S base u.mem fs E) (keep : Changes (entryRanges E exec) u.mem heap)
    (cells : Cells heap E.sp (entryCells E u.regs)) :
    Stage H S base u.mem E mine k heap 0 0 0 [] out cap rows [] := by
  have hit (o : Word) (i : Nat) (v : Word) (mem : (o, i, v) ∈ entryCells E u.regs) :
      readLE heap (E.sp + o) i = v := cells _ mem
  obtain ⟨stack, work, trail⟩ := entry.holds fixed keep
  refine ⟨?_, hit _ _ _ (by simp [entryCells, localCells]),
    .none (hit _ _ _ (by simp [entryCells, scriptCells])) ?_ ?_, stack, entry.short,
    by simpa [stageBlocks, scriptBlocks] using work,
    ⟨_, trail, by simp [stageBlocks, scriptBlocks]⟩⟩
  · have saved := entry.saved
    rw [calleeSaved_all] at saved
    obtain ⟨g3, g5, g12, g13, g14, g15⟩ := saved
    simp only [Cells, EvalCall.cells, EvalCall.stop, List.forall_mem_cons, List.not_mem_nil,
      false_imp_iff, implies_true, and_true, entry.cursor, ← g3, ← g5, ← g12, ← g13, ← g14, ← g15]
    repeat' apply And.intro
    all_goals exact hit _ _ _ (by
      simp [entryCells, openedCells, scriptCells, localCells, entry.checkerArg, entry.vecArg,
        ← entry.flagsArg])
  · rw [BitVec.add_assoc]
    exact hit 296#64 8 0 (by simp [entryCells, scriptCells])
  · rw [BitVec.add_assoc]
    exact hit 304#64 8 0 (by simp [entryCells, scriptCells])

end BtcLean.Impl.ISA.X86.Interpreter
