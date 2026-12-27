import BtcLean.Impl.ISA.RV64.CoreEvalInsertStack
import BtcLean.Impl.ISA.RV64.CoreEvalPushSpare

/-!
  # The interpreter after an insertion into a full stack on RV64

  A handler inserts the copy that is in one of its vectors. The frame of the
  insertion lies below the handler's frame.

  Checked claims:
  * `Loaded.insert`: the larger stack has the copy at its place. The local
    variables and all vectors of the handler are unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open StackBlock (spots)
open X86 (Slots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {Code : Memory → Prop} {P : InsertPlan} {base start m heap : Memory}
  {cell old out array a t item back slot : Word}
  {E : EvalCall} {mine temp : List (Word × Nat)} {i k n room cap : Nat}
  {last bytes : List UInt8} {rows : List StackRow} {vs : List Spare} {g : Nat → Word}
  {u : State} {post : State → Prop}

/-- The state after the insertion. -/
theorem Stage.inserted {j : Nat} (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine j m n old room last out cap rows temp)
    (evenA : array.toNat % 8 = 0)
    (trail : HeapTrail H (growRanges (E.sp - 112#64) E.vec out cap) m heap
      (scriptBlocks a bytes.length ++ [(array, 24 * grown rows.length)]))
    (work : HeapWork H S base heap (stackBlocks array (grown rows.length)
      (insertRow rows i ⟨a, bytes.length, bytes⟩) ++
        (scriptBlocks old room ++ (temp ++ mine))) k)
    (stack : StackVector heap E.vec array (grown rows.length)
      (insertRow rows i ⟨a, bytes.length, bytes⟩))
    (short : bytes.length ≤ 520) :
    Stage H S base start E mine k heap n old room last array (grown rows.length)
      (insertRow rows i ⟨a, bytes.length, bytes⟩) temp := by
  have size : 24 * grown rows.length ≠ 0 := by unfold grown; omega
  have away := (h.away fixed.inside).2
  have low := E.slots (os := growSlots) (by decide)
  have outer (b : Word × Nat) (mem : b ∈ scriptBlocks out (24 * cap)) :
      b ∈ stageBlocks old room out cap rows temp := by simp [stageBlocks, stackBlocks, mem]
  have keep := trail.keeps
  rw [growRanges, ← List.singleton_append, ← growSlots_spots] at keep
  have slots : ∀ r ∈ spots E.sp growSlots ++ (E.vec, 24) :: scriptBlocks out (24 * cap),
      ∀ z ∈ spots E.sp stageSlots, Apart r z := by
    intro r mem z mem'
    have part := E.slots stageSlots_fit z mem'
    rcases List.mem_append.mp mem with mem | mem
    · exact spots_apart (os := growSlots) (by decide) r mem z mem'
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (fixed.apart.mono part).symm
    · exact (h.work.away r (List.mem_append_left _ (outer r mem))).mono_right
        (part.trans fixed.frame.inside)
  have pairs := List.pairwise_append.mp h.work.apart
  obtain ⟨cells, count, payload⟩ := h.locals fixed keep
    slots
    (fun r mem b mem' => by
      have own : b ∈ stageBlocks old room out cap rows temp := List.mem_append_left _ mem'
      rcases List.mem_append.mp mem with mem | mem
      · exact (h.away ((low r mem).trans fixed.frame.inside)).2 b own
      rcases List.mem_cons.mp mem with rfl | mem
      · exact away b own
      · exact ((List.pairwise_append.mp pairs.1).2.2 b mem' r (by simp [stackBlocks, mem])).symm)
  obtain ⟨news, before, own⟩ := h.trail
  refine ⟨cells, count, payload, stack, evenA, ?_, work.perm ?_, _, before.trans trail ?_, ?_⟩
  · intro r mem
    rcases insertRow_mem mem with rfl | mem
    · exact short
    · exact h.short r mem
  · simp only [stageBlocks, List.append_assoc]
    exact List.perm_append_comm_assoc _ _ _
  · rw [growRanges, ← List.singleton_append, ← growSlots_spots]
    intro r mem
    rcases List.mem_append.mp mem with mem | mem
    · exact ⟨E.range, by simp [EvalCall.ranges], low r mem⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, by simp [EvalCall.ranges], .refl⟩
    · exact ⟨r, List.mem_append_right _ (own r (outer r mem)), .refl⟩
  · intro b mem
    simp only [stageBlocks, stackBlocks, blocks_some size, List.mem_append,
      List.mem_singleton] at mem ⊢
    rcases mem with mem | (mem | mem) | mem
    · exact .inr (own b (by simp [stageBlocks, mem]))
    · exact .inl (.inr mem)
    · rcases List.mem_append.mp ((rowBlocks_insert rows i _).mem_iff.mp mem) with mem | mem
      · exact .inl (.inl mem)
      · exact .inr (own b (by simp [stageBlocks, stackBlocks, mem]))
    · exact .inr (own b (by simp [stageBlocks, mem]))

/-- An insertion of one of the vectors into a full stack. -/
theorem Loaded.insert (fixed : EvalFixed p H lib S base start cell E)
    (h : Loaded H S base start E mine (k + 1 + units (24 * grown rows.length)) u.mem n old room
      last out cap rows vs [])
    (mem : ⟨slot, t, bytes⟩ ∈ vs) (short : bytes.length ≤ 520)
    (codeW : ∀ {heap blocks j}, HeapWork H S base heap blocks j → Code heap)
    (code : InsertCode p Code P cell (E.sp - 112#64) E.vec out (E.sp + slot) t
      (readLE base cell 8) back g i rows.length bytes.length)
    (full : rows.length = cap) (few : rows.length ≤ 4000256) (le : i ≤ rows.length)
    (enter : CheckedArrives p u (fun t =>
      Calling (E.sp - 112#64) P.outerRegs t.mem (HeapService.new).base P.outerBack t ∧
      t.regs 10 = word (24 * grown rows.length) ∧
      Changes [insertFrame (E.sp - 112#64)] u.mem t.mem ∧ Slots t.mem (E.sp - 112#64) P.vals))
    (next : ∀ v out' cap' a, CallSite E.sp g back v →
      Loaded H S base start E mine k v.mem n old room last out' cap'
        (insertRow rows i ⟨a, bytes.length, bytes⟩) vs [] → Served p lib post v) :
    Served p lib post u := by
  have eq : E.sp - 112#64 + 112#64 = E.sp := BitVec.sub_add_cancel _ _
  have frame : StackFrame S 4096 112 (E.sp - 112#64) :=
    fixed.frame.callee eq.symm (by decide) (by decide) (by decide)
  have frameLow : Part (growRange (E.sp - 112#64)) E.range := by
    have := E.slots (os := growSlots) (by decide)
    rw [growSlots_spots] at this
    exact this _ (List.mem_singleton_self _)
  have source := h.item fixed _ mem
  dsimp only at source
  have request : Insertion p H S (E.sp - 112#64) u.mem E.vec out cap rows i (E.sp + slot) t
      bytes.length bytes :=
    { source with
      stack := h.stage.stack
      full := full
      small := by omega
      place := le
      outEven := h.stage.even
      vecEven := fixed.vecEven
      inside := fixed.inside
      apart := fixed.apart.mono frameLow
      short := short }
  refine insertStack (mine := scriptBlocks old room ++ (([] ++ vs.flatMap Spare.blocks) ++ mine))
    fixed.ses codeW code frame request (h.stage.work.perm ?_) enter
    fun v array a site evenA trail work stack => ?_
  · simp only [stageBlocks, List.append_assoc]
    exact List.perm_append_comm_assoc _ _ _
  · refine next v array _ a (eq ▸ site) (h.added (os := []) (spill := []) fixed ⟨by simp, by simp⟩
      (h.stage.inserted fixed evenA trail work stack short) ?_)
    simpa [appendRanges, spots] using trail.keeps

end BtcLean.Impl.ISA.RV64.CoreEval
