import BtcLean.Impl.ISA.X86.InterpreterEntry
import BtcLean.Impl.ISA.X86.InterpreterBetween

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
open BtcLean.Impl.ISA.Spend (separatorByte)
open BtcLean.Script (ConditionStack ExecState)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base heap : Memory} {fs exec out : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k cap : Nat} {rows : List StackRow} {u : State} {weight : Int}

/-- The prologue keeps the script stack and the storage. -/
theorem EvalEntry.holds (entry : EvalEntry p H S base fs E exec out cap rows mine k u)
    (fixed : EvalCaller p H lib S base u.mem fs E)
    (keep : Changes (entryRanges E exec) u.mem heap) :
    StackVector heap E.vec out cap rows ∧
      HeapWork H S base heap (stackBlocks out cap rows ++ mine) k ∧
      HeapTrail H E.ranges u.mem heap (stackBlocks out cap rows) := by
  have frame : Part (E.sp + 0#64, 1856) E.range := E.slot 0#64 1856 (by decide)
  have insideS : ∀ r ∈ entryRanges E exec, Part r S := by
    simp only [entryRanges, spots, List.map_cons, List.map_nil, List.forall_mem_cons,
      List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨fixed.errInside, (execParts E.execSize_ge).1.trans entry.execInside,
      (execParts E.execSize_ge).2.trans entry.execInside, frame.trans fixed.frame.inside⟩
  have owned : ∀ r ∈ entryRanges E exec, H.Owned u.mem r.1 r.2 := fun r mem =>
    entry.work.owned ⟨S, List.mem_cons_self, insideS r mem⟩
  have away (r : Word × Nat) (mem : r ∈ entryRanges E exec) (b : Word × Nat)
      (own : b ∈ stackBlocks out cap rows) : Apart r b :=
    ((entry.work.away b (List.mem_append_left _ own)).mono_right (insideS r mem)).symm
  have vec : ∀ r ∈ entryRanges E exec, Apart r (E.vec, 24) := by
    simp only [entryRanges, spots, List.map_cons, List.map_nil, List.forall_mem_cons,
      List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨fixed.errVec.symm, entry.execVec.mono (execParts E.execSize_ge).1,
      entry.execVec.mono (execParts E.execSize_ge).2, fixed.apart.mono frame⟩
  refine ⟨entry.stack.after (.changes keep owned)
      (entry.work.owned (r := (E.vec, 24)) ⟨S, List.mem_cons_self, fixed.inside⟩)
      (fun b mem => Heap.block_owned (entry.work.live b (List.mem_append_left _ mem))) vec
      (fun r mem => entry.stack.apartFront (away r mem))
      (fun r mem b own => away r mem b (List.mem_append_right _ own)),
    entry.work.changes keep fun r mem => ⟨S, List.mem_cons_self, insideS r mem⟩, ?_⟩
  have trail := HeapTrail.start (H := H) (rs := E.ranges) (m := u.mem) |>.changes keep owned (by
    simp only [entryRanges, spots, List.map_cons, List.map_nil, List.forall_mem_cons,
      List.not_mem_nil, false_imp_iff, implies_true, and_true]
    have own : (exec, E.execSize) ∈ E.ranges ++ [] := by
      simp [EvalCall.ranges, entry.blocks _ List.mem_cons_self]
    exact ⟨⟨_, by simp [EvalCall.ranges], .refl⟩, ⟨_, own, (execParts E.execSize_ge).1⟩,
      ⟨_, own, (execParts E.execSize_ge).2⟩, ⟨E.range, by simp [EvalCall.ranges], frame⟩⟩)
  simpa using trail.listed (more := stackBlocks out cap rows) fun b mem => by
    simp [EvalCall.ranges, entry.blocks b (List.mem_cons_of_mem _ mem)]

/-- The blocks after the prologue. There is no payload and no alternative
stack. -/
def entryLayout (out : Word) (cap : Nat) (rows : List StackRow) : Layout :=
  ⟨0, 0, [], out, cap, rows, 0, 0, []⟩

/-- What a tapscript also needs: the budget, and the field for the hash of
the signed output. The status word is not in the execution data. -/
structure TapEntry (m : Memory) (E : EvalCall) (weight : Int) : Prop where
  /-- The status word is somewhere else. -/
  err : Apart (E.exec, 121) (E.err, 4)
  /-- The signature budget. -/
  budget : readLE m (E.exec + 80#64) 8 = BitVec.ofInt 64 weight
  /-- The hash of the signed output is not there yet or right. -/
  filled : ∀ hash, E.single = some hash → readLE m (E.exec + 120#64) 1 = 0 ∨
    readLE m (E.exec + 120#64) 1 = 1 ∧ ShaReply.argument m (E.exec + 88#64) 32#64 = hash

/-- The prologue prepares the execution data. -/
theorem TapEntry.held (tap : TapEntry u.mem E weight) (is : E.version = 3#64)
    (entry : EvalEntry p H S base fs E exec out cap rows mine k u)
    (keep : Changes (entryRanges E exec) u.mem heap)
    (ready : readLE heap (exec + 33#64) 1 = 1)
    (position : readLE heap (exec + 36#64) 4 = 4294967295#64) {items : List (List UInt8)} :
    ExecHeld u.mem heap E.exec E.single (.initial items weight) := by
  have at_ := entry.execAt
  have size : E.execSize = 121 := ite_eq_left is
  have apart := entry.execApart
  rw [size, ← at_] at apart
  rw [← at_] at keep ready position
  have far (o : Word) (n : Nat) (fit : o.toNat + n ≤ 121) (one : SlotsApart (33#64, 1) (o, n))
      (two : SlotsApart (36#64, 4) (o, n)) :
      ∀ r ∈ entryRanges E E.exec, Apart r (E.exec + o, n) := by
    have part : Part (E.exec + o, n) (E.exec, 121) := Part.at_ (s := (E.exec, 121)) o n fit
    exact List.forall_mem_cons.mpr ⟨tap.err.symm.mono_right part, List.forall_mem_cons.mpr
      ⟨one.spots, List.forall_mem_cons.mpr ⟨two.spots, List.forall_mem_singleton.mpr
        ((apart.mono (E.slot 0#64 1856 (by decide))).mono_right part)⟩⟩⟩
  have still (o : Word) (n : Nat) (fit : o.toNat + n ≤ 121)
      (one : SlotsApart (33#64, 1) (o, n)) (two : SlotsApart (36#64, 4) (o, n)) :
      Clear (entryRanges E E.exec) (E.exec + o) n :=
    Clear.apart (r := (E.exec + o, n)) (far o n fit one two)
  refine ⟨ready, position.trans (show _ = word (0xffffffff : UInt32).toNat by decide),
    (keep.read (still 80#64 8 (by decide) (by decide) (by decide))).trans tap.budget,
    fun hash eq => ?_, fun z mem x hit => ?_⟩
  · rw [keep.read (still 120#64 1 (by decide) (by decide) (by decide)),
      keep.argument (still 88#64 32 (by decide) (by decide) (by decide))]
    exact tap.filled hash eq
  · have fits : ∀ z ∈ execStill, z.1.toNat + z.2 ≤ 121 ∧ SlotsApart (33#64, 1) z ∧
        SlotsApart (36#64, 4) z := by decide
    obtain ⟨fit, one, two⟩ := fits z mem
    exact keep x (outside_iff.mpr fun r own hit' => far z.1 z.2 fit one two r own x hit' hit)

/-- The loop state after the prologue is the first state of the reference. -/
theorem EvalEntry.between (entry : EvalEntry p H S base fs E exec out cap rows mine k u)
    (fixed : EvalFixed p H lib S base u.mem fs E) (keep : Changes (entryRanges E exec) u.mem heap)
    (cells : Cells heap E.sp (entryCells E u.regs))
    (held : E.version = 3#64 →
      ExecHeld u.mem heap E.exec E.single (.initial (stackItems rows) weight)) :
    Between H S base u.mem E mine k heap (.initial (stackItems rows) weight)
      (entryLayout out cap rows) := by
  have hit (o : Word) (i : Nat) (v : Word) (mem : (o, i, v) ∈ entryCells E u.regs) :
      readLE heap (E.sp + o) i = v := cells _ mem
  obtain ⟨stack, work, trail⟩ := entry.holds fixed.toEvalCaller keep
  refine ⟨⟨?_, hit 100#64 4 0 (by simp [entryCells, localCells]),
    .none (hit _ _ _ (by simp [entryCells, scriptCells])) ?_ ?_, stack, entry.short,
    by simpa [stageBlocks, scriptBlocks, stackBlocks, rowBlocks, Layout.altBlocks, entryLayout]
      using work,
    ⟨_, trail, by simp [stageBlocks, scriptBlocks, entryLayout]⟩⟩,
    ⟨?_, ?_, ?_, le_rfl, Nat.zero_le _, ⟨fun _ => rfl, fun _ => rfl⟩,
      fun i lt => absurd lt (Nat.not_lt_zero _)⟩,
    by simp [entryLayout], ⟨_, trail, by
      simp [stageBlocks, scriptBlocks, stackBlocks, rowBlocks, Layout.altBlocks, Layout.blocks,
        entryLayout]⟩, rfl, rfl, Nat.zero_le _, held⟩
  · have saved := entry.saved
    rw [calleeSaved_all] at saved
    obtain ⟨g3, g5, g12, g13, g14, g15⟩ := saved
    simp only [Cells, EvalCall.cells, EvalCall.stop, List.forall_mem_cons, List.not_mem_nil,
      false_imp_iff, implies_true, and_true]
    repeat' apply And.intro
    all_goals exact hit _ _ _ (by
      simp [entryCells, openedCells, scriptCells, plainCells, localCells, entry.checkerArg,
        entry.vecArg, ← entry.flagsArg, entry.execArg, entry.execAt, EvalCall.during,
        EvalCall.codeStart, EvalCall.depth, EvalCall.closed, entryLayout, ExecState.initial,
        separatorByte, ConditionStack.ofList_nil, ConditionStack.initial, word,
        g3, g5, g12, g13, g14, g15, entry.cursor])
  · rw [BitVec.add_assoc]
    exact hit 296#64 8 0 (by simp [entryCells, scriptCells])
  · rw [BitVec.add_assoc]
    exact hit 304#64 8 0 (by simp [entryCells, scriptCells])
  · exact hit 320#64 8 0 (by simp [entryCells, scriptCells])
  · rw [BitVec.add_assoc]
    exact hit 328#64 8 0 (by simp [entryCells, scriptCells])
  · rw [BitVec.add_assoc]
    exact hit 336#64 8 0 (by simp [entryCells, scriptCells])

end BtcLean.Impl.ISA.X86.Interpreter
